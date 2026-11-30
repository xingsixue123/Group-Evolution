// Perfect-packing search for zero-slack instances whose bins each hold one
// "big" item (weight > C/2), e.g. the AI (augmented IRUP) class.
// If sum(w) = K*C, a K-bin packing fills every bin exactly. Every big item is in
// its own bin, so the search picks, for each big item, a set of small items
// that fills its bin exactly (patterns of at most maxItems items, enumerated
// up front), as an exact cover over the big types: branch on the big type with
// the fewest usable patterns, fail-first; dead residual states are memoised.
// The small items left over must then fill the K - #big remaining bins exactly
// (a small subset-sum search). Three restarts with a doubling node limit, then a
// large neighbourhood search: drop the bins of the deepest partial cover that
// hold small items usable by the uncovered big items (plus a few random ones)
// and search again with a node limit. Heuristic: returns false when it gives up.
#pragma once
#include <algorithm>
#include <cstdlib>
#include <cstdio>
#include <chrono>
#include <functional>
#include <random>
#include <unordered_set>
#include <utility>
#include <vector>

namespace bigdfs {

typedef long long ll;
typedef std::vector<std::pair<int, int>> Pat;  // (type, count)

struct Search {
    int d = 0, K = 0, maxItems = 4, firstSmall = 0, nbig = 0;
    ll C = 0;
    std::vector<ll> v;
    std::vector<int> b, r;
    std::vector<Pat> pats;
    Pat cur;
    std::vector<std::vector<std::pair<int, int>>> byType;  // type -> (pattern, count)
    std::vector<int> blocked, avail;
    std::vector<int> chosen;
    std::vector<Pat> leafBins;
    std::unordered_set<unsigned long long> failed;
    std::vector<unsigned long long> zob;
    unsigned long long h = 0;
    long nodes = 0, lim = 0, patLimit = 2000000;
    bool limHit = false, overflow = false;
    int restartNo = 0;
    std::mt19937_64 rng{5};
    std::function<bool()> stop;

    void enumerate(int k, ll rem, int cnt) {
        if (overflow) return;
        if (rem == 0) { pats.push_back(cur); if ((long)pats.size() > patLimit) overflow = true; return; }
        if (cnt == maxItems) return;
        int lo = std::max(k, firstSmall), hi = d;
        while (lo < hi) { int mid = (lo + hi) / 2; if (v[mid] > rem) lo = mid + 1; else hi = mid; }
        for (int t = lo; t < d; ++t) {
            if (v[t] * (maxItems - cnt) < rem) break;
            int mx = (int)std::min<ll>(b[t], rem / v[t]);
            mx = std::min(mx, maxItems - cnt);
            for (int c = 1; c <= mx; ++c) {
                cur.push_back({t, c});
                enumerate(t + 1, rem - c * v[t], cnt + c);
                cur.pop_back();
                if (overflow) return;
            }
        }
    }
    bool fits(int p) const { return blocked[p] == 0; }
    void block(int q) {
        if (blocked[q]++ == 0) for (auto& e : pats[q]) avail[e.first]--;
    }
    void unblock(int q) {
        if (--blocked[q] == 0) for (auto& e : pats[q]) avail[e.first]++;
    }
    void take(int p) {
        for (auto& e : pats[p]) {
            int t = e.first, old = r[t];
            r[t] -= e.second;
            for (auto& qc : byType[t]) if (qc.second > r[t] && qc.second <= old) block(qc.first);
            h -= zob[t] * (unsigned long long)e.second;
        }
    }
    void untake(int p) {
        for (auto it = pats[p].rbegin(); it != pats[p].rend(); ++it) {
            int t = it->first, low = r[t];
            r[t] += it->second;
            for (auto& qc : byType[t]) if (qc.second > low && qc.second <= r[t]) unblock(qc.first);
            h += zob[t] * (unsigned long long)it->second;
        }
    }
    // split the remaining small items into k exactly full bins
    long partNodes = 0;
    bool part(int k) {
        if (k == 0) {
            for (int t = 0; t < d; ++t) if (r[t] > 0) return false;
            return true;
        }
        int t0 = -1;
        for (int t = firstSmall; t < d; ++t) if (r[t] > 0) { t0 = t; break; }
        if (t0 < 0) return false;
        Pat bin;
        std::function<bool(int, ll)> sub = [&](int t, ll rem) -> bool {
            if (++partNodes > 200000) return false;
            if (rem == 0) {
                leafBins.push_back(bin);
                if (part(k - 1)) return true;
                leafBins.pop_back();
                return false;
            }
            for (int u = t; u < d; ++u) {
                if (r[u] == 0 || v[u] > rem) continue;
                int mx = (int)std::min<ll>(r[u], rem / v[u]);
                for (int c = mx; c >= 1; --c) {
                    r[u] -= c; bin.push_back({u, c});
                    if (sub(u + 1, rem - c * v[u])) return true;
                    bin.pop_back(); r[u] += c;
                }
            }
            return false;
        };
        r[t0]--; bin.push_back({t0, 1});
        if (sub(t0, C - v[t0])) return true;
        bin.pop_back(); r[t0]++;
        return false;
    }
    std::vector<int> deepest, sameDepth;
    bool cover(int binsUsed) {
        if (chosen.size() > deepest.size()) { deepest = chosen; sameDepth.clear(); }
        else if (chosen.size() == deepest.size() && sameDepth.empty() && chosen != deepest) sameDepth = chosen;
        if (nodes >= lim) { limHit = true; return false; }
        if ((++nodes & 1023) == 0 && stop && stop()) { limHit = true; return false; }
        if (failed.count(h)) return false;
        int bestT = -1; long bestCnt = 1L << 60;
        for (int t = 0; t < firstSmall; ++t) {
            if (r[t] <= 0) continue;
            if (avail[t] == 0) { if (failed.size() < 4000000) failed.insert(h); return false; }
            if (avail[t] < bestCnt) { bestCnt = avail[t]; bestT = t; }
        }
        {
            // small types that fit no remaining pattern must go to the small-only bins
            ll orphan = 0;
            for (int t = firstSmall; t < d; ++t)
                if (r[t] > 0 && avail[t] == 0) orphan += r[t] * v[t];
            if (orphan > (ll)(K - nbig) * C) { if (failed.size() < 4000000) failed.insert(h); return false; }
        }
        if (bestT < 0) {
            std::vector<int> saved = r;
            leafBins.clear();
            partNodes = 0;
            if (part(K - binsUsed)) return true;
            r = saved;
            return false;
        }
        std::vector<int> cand;
        for (auto& qc : byType[bestT]) if (fits(qc.first)) cand.push_back(qc.first);
        std::stable_sort(cand.begin(), cand.end(), [&](int a, int c) { return pats[a].size() < pats[c].size(); });
        if (restartNo > 0)
            for (size_t i = 0; i + 1 < cand.size(); ++i) if (rng() % 3 == 0) std::swap(cand[i], cand[i + 1]);
        for (int p : cand) {
            if (!fits(p)) continue;
            take(p);
            chosen.push_back(p);
            if (cover(binsUsed + 1)) return true;
            chosen.pop_back();
            untake(p);
            if (limHit) return false;
        }
        if (failed.size() < 4000000) failed.insert(h);
        return false;
    }
};

// tw: type weights (nonincreasing), td: demands. On success fills out with K
// bins (patterns over the type indices) and returns true.
inline bool solve(const std::vector<ll>& tw, const std::vector<int>& td, ll C,
                  std::function<bool()> stop, std::vector<Pat>& out, int maxItems = 4) {
    Search S;
    S.d = (int)tw.size(); S.v = tw; S.b = td; S.C = C; S.maxItems = maxItems; S.stop = stop;
    ll sum = 0;
    for (int t = 0; t < S.d; ++t) sum += tw[t] * td[t];
    if (C <= 0 || sum % C != 0) return false;
    S.K = (int)(sum / C);
    while (S.firstSmall < S.d && 2 * S.v[S.firstSmall] > C) ++S.firstSmall;
    for (int t = 0; t < S.firstSmall; ++t) S.nbig += td[t];
    // only meaningful when nearly every bin holds a big item
    if (S.nbig == 0 || S.nbig > S.K || S.K - S.nbig > 3) return false;
    for (int t = 0; t < S.firstSmall; ++t) {
        S.cur = {{t, 1}};
        S.enumerate(t + 1, C - S.v[t], 1);
        if (S.overflow) return false;
        if (stop && (t & 15) == 0 && stop()) return false;
    }
    S.byType.assign(S.d, {});
    for (size_t p = 0; p < S.pats.size(); ++p)
        for (auto& e : S.pats[p]) S.byType[e.first].push_back({(int)p, e.second});
    std::mt19937_64 zr(7);
    S.zob.resize(S.d);
    for (auto& z : S.zob) z = zr();
    auto reset = [&]() {
        S.r = S.b; S.h = 0; S.chosen.clear(); S.limHit = false;
        S.blocked.assign(S.pats.size(), 0);
        S.avail.assign(S.d, 0);
        for (size_t p = 0; p < S.pats.size(); ++p) for (auto& e : S.pats[p]) S.avail[e.first]++;
    };
    auto finish = [&]() {
        out.clear();
        for (int p : S.chosen) out.push_back(S.pats[p]);
        for (auto& bn : S.leafBins) out.push_back(bn);
        return (int)out.size() == S.K;
    };
    // plain restarts first
    long base = 20000;
    for (int it = 0; it < 3; ++it) {
        S.restartNo = it;
        reset();
        S.lim = S.nodes + base * (1L << it);
        if (S.cover(0)) return finish();
        if (stop && stop()) return false;
    }
    // large neighbourhood search around the deepest partial cover found
    for (long round = 0; ; ++round) {
        if (stop && stop()) return false;
        std::vector<int> basePart = S.deepest;
        if (!S.sameDepth.empty() && (S.rng() & 1)) basePart = S.sameDepth;
        S.sameDepth.clear();
        // targeted destroy: free the small items that block the uncovered big types
        {
            std::vector<char> coveredBig(S.d, 0);
            std::vector<int> usedBy(S.d, -1);  // small type -> index in basePart of a bin using it
            for (size_t i = 0; i < basePart.size(); ++i)
                for (auto& e : S.pats[basePart[i]]) {
                    if (e.first < S.firstSmall) coveredBig[e.first] = 1;
                    else usedBy[e.first] = (int)i;
                }
            std::vector<char> drop(basePart.size(), 0);
            for (int u = 0; u < S.firstSmall; ++u) {
                int need = S.b[u];
                int have = 0;
                for (int p : basePart) if (S.pats[p][0].first == u) ++have;
                if (have >= need || S.byType[u].empty()) continue;
                for (int rep = 0; rep < 2; ++rep) {
                    int p = S.byType[u][S.rng() % S.byType[u].size()].first;
                    for (auto& e : S.pats[p])
                        if (e.first >= S.firstSmall && usedBy[e.first] >= 0) drop[usedBy[e.first]] = 1;
                }
            }
            int extra = 2 + (int)(S.rng() % 8);
            for (int k = 0; k < extra && !basePart.empty(); ++k) drop[S.rng() % basePart.size()] = 1;
            std::vector<int> kept;
            for (size_t i = 0; i < basePart.size(); ++i) if (!drop[i]) kept.push_back(basePart[i]);
            basePart.swap(kept);
        }
        S.restartNo = (int)round + 1;
        reset();
        for (int p : basePart) { S.take(p); S.chosen.push_back(p); }
        S.lim = S.nodes + 5000;
        if (S.cover((int)S.chosen.size())) return finish();
    }
    return false;
}

}  // namespace bigdfs
