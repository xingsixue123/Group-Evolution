// 1D bin packing solver: FFD/BFD start + consistent-neighbourhood-style tabu search
// (after Buljubasic & Vasquez 2016) run in several threads with different seeds.
// Reads n, C, n weights on stdin; prints B then the 1-based bin of every item.
// Column generation + LP-guided diving threads (cg.h) run alongside; on zero-slack
// instances whose bins each hold one big item, an exact-cover search (bigdfs.hpp).
// Time: per-instance budget = min(90 s, 8% of BPP_TIME_POOL); stops early at the lower bound.
#include <algorithm>
#include <atomic>
#include <chrono>
#include <climits>
#include <cmath>
#include <functional>
#include <string>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <iostream>
#include <mutex>
#include <numeric>
#include <random>
#include <thread>
#include <vector>
#include <sched.h>

typedef long long ll;
using namespace std;

static chrono::steady_clock::time_point T0;
static double elapsed() {
    return chrono::duration<double>(chrono::steady_clock::now() - T0).count();
}

static int n;
static ll C;
static vector<ll> w;
static atomic<int> LB;

// ---------------- global incumbent ----------------
static mutex gmu;
static vector<int> gBest;  // bin index (0-based) per item
static atomic<int> gBestCnt;
static atomic<bool> gStop;
static double gDeadline;

static bool validAssign(const vector<int>& assign, int cnt) {
    if ((int)assign.size() != n || cnt <= 0) return false;
    vector<ll> ld(cnt, 0);
    for (int i = 0; i < n; ++i) {
        if (assign[i] < 0 || assign[i] >= cnt) return false;
        ld[assign[i]] += w[i];
    }
    for (ll x : ld)
        if (x > C || x == 0) return false;
    return true;
}

static void publish(const vector<int>& assign, int cnt) {
    if (cnt >= gBestCnt.load() || !validAssign(assign, cnt)) return;
    lock_guard<mutex> lk(gmu);
    if (cnt < gBestCnt.load()) {
        gBest = assign;
        gBestCnt = cnt;
        if (cnt <= LB) gStop = true;
    }
}

// ---------------- bounds ----------------
static int lowerBound() {
    ll sum = 0;
    for (ll x : w) sum += x;
    int L1 = (int)((sum + C - 1) / C);
    // L2 (Martello-Toth) over all thresholds K <= C/2
    vector<ll> s = w;
    sort(s.begin(), s.end());
    int best = L1;
    vector<ll> ks;
    ks.push_back(0);
    for (ll x : s)
        if (2 * x <= C) ks.push_back(x);
    ks.erase(unique(ks.begin(), ks.end()), ks.end());
    for (ll K : ks) {
        ll n1 = 0, n2 = 0, s2 = 0, s3 = 0;
        for (ll x : s) {
            if (x > C - K) n1++;
            else if (2 * x > C) { n2++; s2 += x; }
            else if (x >= K) s3 += x;
        }
        ll free2 = n2 * C - s2;
        ll extra = s3 - free2;
        ll lb = n1 + n2 + (extra > 0 ? (extra + C - 1) / C : 0);
        if (lb > best) best = (int)lb;
    }
    return best;
}

// ---------------- constructive heuristics ----------------
static int ffd(vector<int>& assign, bool bestFit) {
    vector<int> ord(n);
    iota(ord.begin(), ord.end(), 0);
    stable_sort(ord.begin(), ord.end(), [](int a, int b) { return w[a] > w[b]; });
    vector<ll> rem;
    assign.assign(n, -1);
    for (int i : ord) {
        int b = -1;
        if (!bestFit) {
            for (size_t j = 0; j < rem.size(); ++j)
                if (rem[j] >= w[i]) { b = (int)j; break; }
        } else {
            ll bestRem = C + 1;
            for (size_t j = 0; j < rem.size(); ++j)
                if (rem[j] >= w[i] && rem[j] - w[i] < bestRem) { bestRem = rem[j] - w[i]; b = (int)j; }
        }
        if (b < 0) { b = (int)rem.size(); rem.push_back(C); }
        rem[b] -= w[i];
        assign[i] = b;
    }
    return (int)rem.size();
}

// ---------------- local search (CNS) ----------------
// State for a target of m bins: m-2 "regular" bins (always feasible) and a set S of
// unassigned items. Success when S can be packed into 2 bins.
struct PairE {
    ll sum;
    int a, b;  // indices into S (b = -1 for single)
};

struct LS {
    mt19937_64 rng;
    vector<vector<int>> bins;
    vector<ll> load;
    vector<int> S;
    ll wS = 0;
    vector<ll> tabuOut;   // item cannot leave its bin before this iteration
    vector<int> tabuBin;  // bin the item last left for S
    vector<ll> tabuIn;    // ... and cannot re-enter it before this iteration
    ll iter = 0;
    vector<uint64_t> bs;  // bitset scratch for the 2-bin test
    int tenMin = 3, tenMax = 10;

    LS(uint64_t seed) : rng(seed), tabuOut(n, 0), tabuBin(n, -1), tabuIn(n, 0) {}

    void loadFrom(const vector<int>& assign, int cnt) {
        bins.assign(cnt, {});
        load.assign(cnt, 0);
        S.clear();
        wS = 0;
        for (int i = 0; i < n; ++i) { bins[assign[i]].push_back(i); load[assign[i]] += w[i]; }
        fill(tabuOut.begin(), tabuOut.end(), 0);
        fill(tabuIn.begin(), tabuIn.end(), 0);
    }

    void toS(int i, int fromBin) {
        S.push_back(i);
        wS += w[i];
        tabuBin[i] = fromBin;
    }

    void removeBin(int b) {
        for (int i : bins[b]) toS(i, -1);
        bins[b] = bins.back();
        load[b] = load.back();
        bins.pop_back();
        load.pop_back();
    }

    // can S be split into two bins?  returns the subset for bin 1 via mask in `part` (S index list)
    bool fits2(vector<char>* part) {
        if (wS > 2 * C) return false;
        if (wS <= C) { if (part) part->assign(S.size(), 1); return true; }
        // greedy first: FFD of S into 2 bins
        vector<int> ord(S.size());
        iota(ord.begin(), ord.end(), 0);
        sort(ord.begin(), ord.end(), [&](int a, int b) { return w[S[a]] > w[S[b]]; });
        ll l1 = 0, l2 = 0;
        vector<char> pp(S.size(), 0);
        bool ok = true;
        for (int k : ord) {
            if (l1 + w[S[k]] <= C) { l1 += w[S[k]]; pp[k] = 1; }
            else if (l2 + w[S[k]] <= C) l2 += w[S[k]];
            else { ok = false; break; }
        }
        if (ok) { if (part) *part = pp; return true; }
        // exact subset-sum: need a subset with sum in [wS - C, C]
        ll lo = wS - C;
        if (S.size() <= 20) {
            // enumerate sums with predecessor tracking (sorted unique), capped at C
            vector<pair<ll, int>> sums;  // (sum, mask) -- masks fit in int for <= 20 items
            sums.push_back({0, 0});
            for (size_t k = 0; k < S.size(); ++k) {
                size_t sz = sums.size();
                for (size_t t = 0; t < sz; ++t) {
                    ll s2 = sums[t].first + w[S[k]];
                    if (s2 <= C) {
                        if (s2 >= lo) {
                            if (part) {
                                int mask = sums[t].second | (1 << k);
                                part->assign(S.size(), 0);
                                for (size_t q = 0; q < S.size(); ++q) (*part)[q] = (mask >> q) & 1;
                            }
                            return true;
                        }
                        sums.push_back({s2, sums[t].second | (1 << k)});
                    }
                }
                sort(sums.begin(), sums.end());
                sums.erase(unique(sums.begin(), sums.end(),
                                  [](const pair<ll, int>& a, const pair<ll, int>& b) { return a.first == b.first; }),
                           sums.end());
                if (sums.size() > 2000000) break;
            }
            return false;
        }
        return false;  // large S: only the greedy test
    }

    // one tabu iteration over Swap(p,q) moves bin<->S, p in 0..2, q in 1..2;
    // only moves with gain >= 0 (w(S) non-increasing). Returns false if none.
    bool tabuStep(vector<PairE>& P) {
        P.clear();
        int s = (int)S.size();
        for (int a = 0; a < s; ++a) {
            P.push_back({w[S[a]], a, -1});
            for (int b = a + 1; b < s; ++b) P.push_back({w[S[a]] + w[S[b]], a, b});
        }
        sort(P.begin(), P.end(), [](const PairE& x, const PairE& y) { return x.sum < y.sum; });
        ll bestGain = -1;
        int bestDS = INT_MIN;  // secondary: increase of |S|
        int cnt = 0;
        int bb = -1, ba1 = -1, ba2 = -1, bp = -1;
        int m = (int)bins.size();
        for (int b = 0; b < m; ++b) {
            const vector<int>& it = bins[b];
            int k = (int)it.size();
            ll slack = C - load[b];
            int nsub = 1 + k + k * (k - 1) / 2;
            int x = -1, y = -1;
            for (int sidx = 0; sidx < nsub; ++sidx) {
                if (sidx == 0) { x = -1; y = -1; }
                else if (sidx <= k) { x = sidx - 1; y = -1; }
                else {
                    if (sidx == k + 1) { x = 0; y = 1; }
                    else if (++y >= k) { ++x; y = x + 1; }
                }
                if (x >= 0 && tabuOut[it[x]] > iter) continue;
                if (y >= 0 && tabuOut[it[y]] > iter) continue;
                ll wa = (x >= 0 ? w[it[x]] : 0) + (y >= 0 ? w[it[y]] : 0);
                ll cap = slack + wa;
                int na = (x >= 0) + (y >= 0);
                int lo = 0, hi = (int)P.size();
                while (lo < hi) {
                    int mid = (lo + hi) >> 1;
                    if (P[mid].sum <= cap) lo = mid + 1; else hi = mid;
                }
                for (int p = lo - 1; p >= 0; --p) {
                    ll gain = P[p].sum - wa;
                    if (gain < bestGain || gain < 0) break;
                    int nb = 1 + (P[p].b >= 0);
                    int i1 = S[P[p].a], i2 = P[p].b >= 0 ? S[P[p].b] : -1;
                    if ((tabuBin[i1] == b && tabuIn[i1] > iter) || (i2 >= 0 && tabuBin[i2] == b && tabuIn[i2] > iter))
                        continue;
                    if (gain == 0 && na == nb) {
                        if (na == 1) continue;
                        ll a1 = w[it[x]], a2 = w[it[y]], b1 = w[i1], b2 = w[i2];
                        if ((a1 == b1 && a2 == b2) || (a1 == b2 && a2 == b1)) continue;
                    }
                    int ds = na - nb;
                    if (gain > bestGain || (gain == bestGain && ds > bestDS)) {
                        bestGain = gain; bestDS = ds; cnt = 1; bb = b; ba1 = x; ba2 = y; bp = p;
                    } else if (gain == bestGain && ds == bestDS && rng() % (++cnt) == 0) {
                        bb = b; ba1 = x; ba2 = y; bp = p;
                    }
                    if (gain == 0) continue;  // a gain-0 move with a better |S| change may lie lower
                    break;
                }
            }
        }
        if (bb < 0) return false;
        vector<int>& it = bins[bb];
        int i1 = S[P[bp].a], i2 = P[bp].b >= 0 ? S[P[bp].b] : -1;
        int r1 = ba1 >= 0 ? it[ba1] : -1, r2 = ba2 >= 0 ? it[ba2] : -1;
        int sa = P[bp].a, sb = P[bp].b;
        if (sb > sa) { S[sb] = S.back(); S.pop_back(); S[sa] = S.back(); S.pop_back(); }
        else { S[sa] = S.back(); S.pop_back(); }
        wS -= w[i1] + (i2 >= 0 ? w[i2] : 0);
        if (ba2 >= 0) { it[ba2] = it.back(); it.pop_back(); }
        if (ba1 >= 0) { it[ba1] = it.back(); it.pop_back(); }
        int ten = tenMin + (int)(rng() % (tenMax - tenMin + 1));
        if (r1 >= 0) { toS(r1, bb); load[bb] -= w[r1]; tabuIn[r1] = iter + ten; }
        if (r2 >= 0) { toS(r2, bb); load[bb] -= w[r2]; tabuIn[r2] = iter + ten; }
        it.push_back(i1); load[bb] += w[i1]; tabuOut[i1] = iter + ten;
        if (i2 >= 0) { it.push_back(i2); load[bb] += w[i2]; tabuOut[i2] = iter + ten; }
        ++iter;
        return true;
    }

    // descent between bins: moves/swaps that send net weight from a less loaded bin to a
    // more loaded one (sum of squared loads increases). Returns number of moves made.
    int descent(int maxPairs) {
        int m = (int)bins.size();
        int moves = 0;
        bool improved = true;
        int rounds = 0;
        while (improved && rounds++ < 3) {
            improved = false;
            long long pairs = (ll)m * (m - 1) / 2;
            bool full = pairs <= maxPairs;
            long long todo = full ? pairs : maxPairs;
            int b1 = 0, b2 = 0;
            for (long long t = 0; t < todo; ++t) {
                if (full) { if (++b2 >= m) { ++b1; b2 = b1 + 1; } if (t == 0) { b1 = 0; b2 = 1; } }
                else { b1 = (int)(rng() % m); b2 = (int)(rng() % m); if (b1 == b2) continue; }
                if (b1 >= m || b2 >= m) break;
                int hiB = load[b1] >= load[b2] ? b1 : b2, loB = hiB == b1 ? b2 : b1;
                if (tryImprovePair(hiB, loB)) { improved = true; ++moves; }
            }
        }
        return moves;
    }

    // try to move positive net weight from bin lo to bin hi (largest feasible delta)
    bool tryImprovePair(int hi, int lo) {
        vector<int>& H = bins[hi];
        vector<int>& L = bins[lo];
        ll slackH = C - load[hi];
        if (slackH == 0) return false;
        ll bestD = 0;
        int h1 = -1, h2 = -1, l1 = -1, l2 = -1;
        int kh = (int)H.size(), kl = (int)L.size();
        // A from H (|A|<=2), B from L (|B| in 1..2), delta = w(B)-w(A) in (0, slackH]
        for (int x = -1; x < kh; ++x)
            for (int y = (x < 0 ? -1 : x); y < kh; ++y) {
                if (x < 0 && y >= 0) break;
                int yy = (y == x) ? -1 : y;  // y==x encodes single
                if (x >= 0 && y == x) yy = -1;
                ll wa = (x >= 0 ? w[H[x]] : 0) + (yy >= 0 ? w[H[yy]] : 0);
                for (int u = 0; u < kl; ++u)
                    for (int v = u; v < kl; ++v) {
                        int vv = (v == u) ? -1 : v;
                        ll wb = w[L[u]] + (vv >= 0 ? w[L[vv]] : 0);
                        ll d = wb - wa;
                        if (d > bestD && d <= slackH) {
                            // L must not become empty unless... keep bins non-empty
                            int remainL = kl - 1 - (vv >= 0) + (x >= 0) + (yy >= 0);
                            if (remainL <= 0) continue;
                            bestD = d; h1 = x; h2 = yy; l1 = u; l2 = vv;
                            if (d == slackH) goto done;
                        }
                    }
            }
    done:
        if (bestD <= 0) return false;
        {
            int a1 = h1 >= 0 ? H[h1] : -1, a2 = h2 >= 0 ? H[h2] : -1;
            int b1 = L[l1], b2 = l2 >= 0 ? L[l2] : -1;
            auto eraseIdx = [](vector<int>& v, int i1, int i2) {
                if (i2 >= 0 && i2 > i1) { v[i2] = v.back(); v.pop_back(); v[i1] = v.back(); v.pop_back(); }
                else if (i2 >= 0) { v[i1] = v.back(); v.pop_back(); v[i2] = v.back(); v.pop_back(); }
                else { v[i1] = v.back(); v.pop_back(); }
            };
            if (h1 >= 0) eraseIdx(H, h1, h2);
            eraseIdx(L, l1, l2);
            H.push_back(b1); if (b2 >= 0) H.push_back(b2);
            if (a1 >= 0) L.push_back(a1);
            if (a2 >= 0) L.push_back(a2);
            load[hi] += bestD;
            load[lo] -= bestD;
        }
        return true;
    }

    void perturb(int k) {
        if (bins.empty()) return;
        for (int t = 0; t < k; ++t) {
            int b = (int)(rng() % bins.size());
            if (bins[b].size() <= 1) continue;
            int x = (int)(rng() % bins[b].size());
            int i = bins[b][x];
            bins[b][x] = bins[b].back();
            bins[b].pop_back();
            load[b] -= w[i];
            toS(i, b);
            tabuIn[i] = iter + tenMax;
        }
    }

    // build a full assignment from regular bins + S split into 2 bins
    vector<int> fullAssign(const vector<char>& part) {
        vector<int> a(n, -1);
        int m = (int)bins.size();
        for (int b = 0; b < m; ++b)
            for (int i : bins[b]) a[i] = b;
        bool used1 = false, used2 = false;
        for (size_t k = 0; k < S.size(); ++k) {
            if (part[k]) { a[S[k]] = m; used1 = true; }
            else { a[S[k]] = m + 1; used2 = true; }
        }
        // compact if a bin is unused
        int cnt = m + used1 + used2;
        if (!used1 && used2)
            for (int& x : a) if (x == m + 1) x = m;
        (void)cnt;
        return a;
    }

    // set up the partial solution for a target of (current full count - 1) bins:
    // dissolve 3 bins into S, keep the rest regular
    void startTarget() {
        int m = (int)bins.size();
        for (int r = 0; r < 3 && !bins.empty(); ++r) {
            int b = 0;
            m = (int)bins.size();
            if (rng() % 3 == 0) b = (int)(rng() % m);
            else
                for (int j = 1; j < m; ++j)
                    if (load[j] < load[b] || (load[j] == load[b] && rng() % 2)) b = j;
            removeBin(b);
        }
    }

    void run() {
        vector<PairE> P;
        vector<char> part;
        int fullCnt;
        {
            lock_guard<mutex> lk(gmu);
            fullCnt = gBestCnt.load();
            loadFrom(gBest, fullCnt);
        }
        if (fullCnt <= LB || fullCnt <= 3) return;  // tiny incumbents are left to the other threads / LB
        startTarget();  // regular = fullCnt - 3, target fullCnt - 1
        ll noImp = 0;
        ll bestW = wS;
        ll limit = 20000;
        while (!gStop.load()) {
            if (elapsed() > gDeadline) { gStop = true; return; }
            int target = (int)bins.size() + 2;
            if (gBestCnt.load() <= target) {
                // someone else reached this target already: restart from the global best
                lock_guard<mutex> lk(gmu);
                fullCnt = gBestCnt.load();
                if (fullCnt <= LB || fullCnt <= 3) return;
                loadFrom(gBest, fullCnt);
                startTarget();
                bestW = wS; noImp = 0;
                continue;
            }
            if (fits2(&part)) {
                vector<int> a = fullAssign(part);
                int cnt = 0;
                for (int x : a) cnt = max(cnt, x + 1);
                publish(a, cnt);
                if (cnt <= LB || cnt <= 3) return;
                loadFrom(a, cnt);
                startTarget();
                bestW = wS; noImp = 0;
                continue;
            }
            if (!tabuStep(P)) {
                ++iter;
                if (descent(4000) == 0) perturb(1 + (int)(rng() % 2));
                continue;
            }
            if (wS < bestW) { bestW = wS; noImp = 0; }
            else if (++noImp > limit) {
                descent(4000);
                perturb(1 + (int)(rng() % 3));
                noImp = 0;
                bestW = wS;
            }
        }
    }
};

#include "cg.h"
#include "bigdfs.hpp"

// Zero-slack instances with one big item (> C/2) in nearly every bin (AI class):
// exact-cover search over the exactly-full patterns of the big items (bigdfs.hpp).
static void bigThread() {
    vector<int> ord(n);
    iota(ord.begin(), ord.end(), 0);
    stable_sort(ord.begin(), ord.end(), [](int a, int b) { return w[a] > w[b]; });
    vector<ll> tw;
    vector<int> td;
    vector<vector<int>> titems;
    for (int i : ord) {
        if (tw.empty() || tw.back() != w[i]) { tw.push_back(w[i]); td.push_back(0); titems.push_back({}); }
        td.back()++;
        titems.back().push_back(i);
    }
    vector<bigdfs::Pat> out;
    bool ok = bigdfs::solve(tw, td, C, [] { return gStop.load() || elapsed() > gDeadline; }, out);
    if (getenv("BPP_VERBOSE")) fprintf(stderr, "bigdfs ok=%d bins=%zu t=%.2f\n", (int)ok, out.size(), elapsed());
    if (!ok) return;
    vector<int> a(n, -1);
    vector<size_t> nxt(tw.size(), 0);
    for (size_t b = 0; b < out.size(); ++b)
        for (auto& e : out[b])
            for (int k = 0; k < e.second; ++k) {
                if (nxt[e.first] >= titems[e.first].size()) return;
                a[titems[e.first][nxt[e.first]++]] = (int)b;
            }
    for (int x : a) if (x < 0) return;
    publish(a, (int)out.size());
}

static void cgThread(uint64_t seed, double pert) {
    CGSolver cg(seed);
    if (pert > 0) { cg.perturb = true; cg.pertMag = pert; }
    {
        lock_guard<mutex> lk(gmu);
        cg.seedFromAssign(gBest);
    }
    bool first = true;
    while (!gStop.load() && elapsed() < gDeadline) {
        int target = gBestCnt.load() - 1;
        if (target < LB.load()) break;
        vector<int> asg;
        cg.pricingExact = true;
        int nb = cg.dive(target, gDeadline, asg);
        if (first && cg.pricingExact && cg.lastLP > 0) {
            int lb2 = (int)ceil(cg.lastLP / (1.0 + 1e-8) - 1e-6);  // safety margin for rounding errors
            if (cg.lastExact) lb2 = min(lb2, target + 1);  // exact-fill LP only refutes `target` bins
            if (lb2 > LB.load()) LB = lb2;
            first = false;
            if (getenv("BPP_VERBOSE")) fprintf(stderr, "LP %.6f lb %d t=%.2f\n", cg.lastLP, lb2, elapsed());
        }
        if (nb < INT_MAX) publish(asg, nb);
        if (getenv("BPP_VERBOSE")) fprintf(stderr, "dive -> %d (best %d) t=%.2f\n", nb, gBestCnt.load(), elapsed());
        if (gBestCnt.load() <= LB.load()) { gStop = true; break; }
    }
}


static int availableCores() {
    cpu_set_t cs;
    CPU_ZERO(&cs);
    if (sched_getaffinity(0, sizeof(cs), &cs) == 0) {
        int c = CPU_COUNT(&cs);
        if (c > 0) return c;
    }
    unsigned h = thread::hardware_concurrency();
    return h ? (int)h : 1;
}

int main() {
    T0 = chrono::steady_clock::now();
    ios_base::sync_with_stdio(false);
    cin.tie(NULL);
    ll nn;
    if (!(cin >> nn) || nn <= 0) return 1;
    if (!(cin >> C) || C <= 0) return 1;
    n = (int)nn;
    w.resize(n);
    for (int i = 0; i < n; ++i)
        if (!(cin >> w[i])) return 1;

    // time: a geometric share of the remaining pool (most instances stop much earlier, at the
    // lower bound), so hard instances get more time and the pool can never run out
    double budget = 20.0;
    if (const char* e = getenv("BPP_TIME_POOL")) {
        double pool = atof(e);
        budget = min(90.0, 0.08 * pool);
        budget = max(budget, min(2.0, 0.5 * pool));
        budget = min(budget, 0.9 * pool);
    }
    if (const char* e = getenv("BPP_CAP")) budget = min(budget, atof(e));  // local experiments only
    gDeadline = budget;
    if (gDeadline < 0.05) gDeadline = 0.05;

    LB = lowerBound();
    vector<int> a1, a2;
    int c1 = ffd(a1, false), c2 = ffd(a2, true);
    gBest = c2 < c1 ? a2 : a1;
    gBestCnt = min(c1, c2);
    gStop = gBestCnt.load() <= LB;

    if (!gStop.load()) {
        int nt = min(4, availableCores());
        if (const char* e = getenv("BPP_THREADS")) nt = max(1, atoi(e));
        vector<thread> th;
        vector<LS*> ls;
        const char* mode = getenv("BPP_MODE");
        bool onlyCG = mode && string(mode) == "cg";
        bool noCG = mode && string(mode) == "cns";
        // 4 cores: 2 LP-diving threads + 2 CNS threads; 2-3 cores: 1 + rest; 1 core: CNS only
        // (with a single core the CG thread alone: it reaches K on more classes than the tabu search)
        int ncg = noCG ? 0 : onlyCG ? max(1, nt) : (nt >= 4 ? 2 : 1);
        if (const char* e = getenv("BPP_NCG")) ncg = atoi(e);
        int nls = onlyCG ? 0 : max(0, nt - ncg);
        if (nls == 0 && ncg == 0 && nt > 0) nls = 1;
        if (nt == 0) ncg = 0;
        for (int t = 0; t < ncg; ++t) th.emplace_back([t] { cgThread(99991ULL + 1000003ULL * t, t % 2 ? 1e-5 : 1e-6); });
        // zero-slack instance with big items: one tabu thread runs the big-item search instead
        bool big = false;
        {
            ll sum = 0;
            for (ll x : w) sum += x;
            int nbig = 0;
            for (ll x : w) if (2 * x > C) ++nbig;
            int K = (int)(sum / C);
            big = sum % C == 0 && K == LB.load() && nbig > 0 && nbig <= K && K - nbig <= 3 && !getenv("BPP_NOBIG");
        }
        if (big) { th.emplace_back(bigThread); if (nls > 0) --nls; }
        for (int t = 0; t < nls; ++t) ls.push_back(new LS(1234567ULL + 7919ULL * t));
        for (int t = 0; t < nls; ++t) { LS* p = ls[t]; th.emplace_back([p] { p->run(); }); }  // never freed
        for (auto& x : th) x.detach();
        // the main thread owns the deadline: workers may be inside a long step
        while (!gStop.load() && gBestCnt.load() > LB.load() && elapsed() < gDeadline) this_thread::sleep_for(chrono::milliseconds(2));
        gStop = true;
    }

    // output (verify first; fall back to FFD if anything is off)
    vector<int> out;
    int cnt;
    {
        lock_guard<mutex> lk(gmu);
        out = gBest;
        cnt = gBestCnt.load();
    }
    vector<ll> ld(cnt, 0);
    bool ok = true;
    for (int i = 0; i < n; ++i) {
        if (out[i] < 0 || out[i] >= cnt) { ok = false; break; }
        ld[out[i]] += w[i];
    }
    if (ok)
        for (ll x : ld)
            if (x > C || x == 0) ok = false;
    if (!ok) { out = a1; cnt = c1; }
    string s = to_string(cnt) + "\n";
    for (int i = 0; i < n; ++i) {
        if (i) s += ' ';
        s += to_string(out[i] + 1);
    }
    s += '\n';
    fwrite(s.data(), 1, s.size(), stdout);
    fflush(stdout);
    _Exit(0);
}
