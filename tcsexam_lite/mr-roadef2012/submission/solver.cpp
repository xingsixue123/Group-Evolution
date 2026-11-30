// Machine reassignment (ROADEF/EURO 2012) — local search + LNS with node-limited
// small subproblems (depth-first branch and bound over a few machines).
// (P0035 + export-consolidation subproblems: once machine costs no longer
// exceed the move costs, half of the LNS subproblems are consolSub ones, which
// target processes moved to machines with nonzero move cost; see consolSub.)
// This version (built on pool candidate P0035) adds a third LNS subproblem
// mode, "location repair": the seed is a process sitting on a machine with a
// positive machine move cost from its initial machine; the subproblem takes
// that machine, the initial machine and machines with zero move cost from the
// initial machine (its location on the benchmark instances), so the branch
// and bound can make room there and bring the process back. Its probability
// adapts to its gain per unit of work (between 0.05 and 0.6).
// Limitations: an initial machine with more than 64 zero-cost partners gets an
// empty partner list, and its moved processes are never seeds, so the mode is
// off for them (e.g. on b_7 every machine has 79 partners: the mode never
// fires there). If the zero-cost group yields fewer machines than the chosen
// subproblem size, the remaining machines come from P0035's generic partner
// selection, not from the group.
//
//   ./solver MODEL_FILE INITIAL_ASSIGNMENT_FILE OUTPUT_FILE
// budget (seconds) in env MR_INSTANCE_SECONDS (or MR_TIME_POOL).
//
// Safety: the initial assignment (always feasible) is written at once; better
// solutions overwrite the file in place with a fixed-width format through a
// single pwrite, and only after a from-scratch feasibility/cost check.

#include <algorithm>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fcntl.h>
#include <string>
#include <unistd.h>
#include <vector>

using std::vector;
typedef long long ll;
static const int MAXR = 64;   // per-resource stack buffers (the spec allows far fewer resources)
static const int MAXK = 16;   // machines per LNS subproblem

// ---------------------------------------------------------------- timing
static std::chrono::steady_clock::time_point T0;
static double elapsed() {
    return std::chrono::duration<double>(std::chrono::steady_clock::now() - T0).count();
}
static double STOP_AT = 280;
static int TRACE = getenv("MR_TRACE") ? 1 : 0;
static long long WORK = getenv("MR_WORK") ? atoll(getenv("MR_WORK")) : 0;  // test mode: deterministic node budget

// ---------------------------------------------------------------- rng
struct Rng {
    uint64_t s;
    explicit Rng(uint64_t seed) : s(seed * 0x9E3779B97F4A7C15ULL + 1) {}
    inline uint64_t next() { s ^= s >> 12; s ^= s << 25; s ^= s >> 27; return s * 0x2545F4914F6CDD1DULL; }
    inline int below(int n) { return (int)((next() >> 33) % (uint64_t)n); }
    inline double unif() { return (next() >> 11) * (1.0 / 9007199254740992.0); }
};
static Rng rng(20120901);

// ---------------------------------------------------------------- reader
struct Reader {
    char* buf; size_t pos = 0, len = 0;
    explicit Reader(const char* path) {
        FILE* f = fopen(path, "rb");
        if (!f) { fprintf(stderr, "cannot open %s\n", path); exit(1); }
        fseek(f, 0, SEEK_END); len = ftell(f); fseek(f, 0, SEEK_SET);
        buf = (char*)malloc(len + 1);
        if (fread(buf, 1, len, f) != len) { fprintf(stderr, "read error\n"); exit(1); }
        fclose(f); buf[len] = 0;
    }
    ~Reader() { free(buf); }
    ll next() {
        while (pos < len && (buf[pos] < '0' || buf[pos] > '9') && buf[pos] != '-') pos++;
        bool neg = false;
        if (pos < len && buf[pos] == '-') { neg = true; pos++; }
        ll v = 0;
        while (pos < len && buf[pos] >= '0' && buf[pos] <= '9') v = v * 10 + (buf[pos++] - '0');
        return neg ? -v : v;
    }
};

// ---------------------------------------------------------------- instance
static int R, M, S, P, NB, L, N, W;       // W = words per service bitset
static vector<char> isT;                   // [R]
static vector<ll> loadW;                   // [R]
static vector<ll> cap, safeC;              // [M*R]
static vector<int> mLoc, mNb;              // [M]
static vector<int> mmc;                    // [M*M]
static vector<int> spreadMin;              // [S]
static vector<vector<int>> deps, rdeps;    // [S]
static vector<int> pSvc;                   // [P]
static vector<int> req;                    // [P*R]
static vector<ll> pmcost;                  // [P]
static vector<int> bR1, bR2; static vector<ll> bT, bW;
static ll wPMC, wSMC, wMMC;
static vector<int> orig;                   // [P]
static vector<ll> penW;                    // [P] current search penalty if moved
static vector<ll> penBase;                 // [P] sum of transient load weight * req
static vector<vector<int>> svcProcs;       // [S]

// ---------------------------------------------------------------- state
struct State {
    vector<int> asg;          // [P], -1 = unplaced (during compound moves)
    vector<ll> used, trs;     // [M*R]; trs = transient ghost of moved-away procs
    vector<uint64_t> bits;    // [S*W] service s present on machine m
    vector<int> locCnt;       // [S*L]
    vector<int> nbCnt;        // [S*N]
    vector<int> spread;       // [S]
    vector<int> moved;        // [S]
    vector<int> hist;         // [P+2]
    int maxMoved = 0;
    vector<ll> mcost;         // [M] load + balance cost of machine
    ll sumMach = 0, sumPmc = 0, sumMmc = 0;
    vector<vector<int>> procs;  // [M]
    vector<int> posIn;          // [P] index of p in procs[asg[p]]

    ll sumPen = 0;            // search-only penalty of moved processes (transient room held)
    ll total() const { return sumMach + wPMC * sumPmc + wSMC * maxMoved + wMMC * sumMmc; }
    ll ptotal() const { return total() + sumPen; }

    ll machCost(int m) const {
        const ll* u = &used[(size_t)m * R];
        const ll* sc = &safeC[(size_t)m * R];
        ll c = 0;
        for (int r = 0; r < R; ++r) { ll o = u[r] - sc[r]; if (o > 0) c += loadW[r] * o; }
        const ll* cp = &cap[(size_t)m * R];
        for (int b = 0; b < NB; ++b) {
            ll t = bT[b] * (cp[bR1[b]] - u[bR1[b]]) - (cp[bR2[b]] - u[bR2[b]]);
            if (t > 0) c += bW[b] * t;
        }
        return c;
    }
    inline void refreshMach(int m) { ll c = machCost(m); sumMach += c - mcost[m]; mcost[m] = c; }

    inline void incMoved(int s) {
        int o = moved[s]++; hist[o]--; hist[o + 1]++;
        if (o + 1 > maxMoved) maxMoved = o + 1;
    }
    inline void decMoved(int s) {
        int o = moved[s]--; hist[o]--; hist[o - 1]++;
        if (o == maxMoved && hist[o] == 0) maxMoved--;
    }

    void remove(int p) {
        int m = asg[p], s = pSvc[p], o = orig[p];
        const int* rq = &req[(size_t)p * R];
        ll* u = &used[(size_t)m * R];
        for (int r = 0; r < R; ++r) u[r] -= rq[r];
        if (m != o) {
            ll* g = &trs[(size_t)o * R];
            for (int r = 0; r < R; ++r) if (isT[r]) g[r] -= rq[r];
            sumPmc -= pmcost[p]; decMoved(s); sumPen -= penW[p];
        }
        sumMmc -= mmc[(size_t)o * M + m];
        bits[(size_t)s * W + (m >> 6)] &= ~(1ULL << (m & 63));
        if (--locCnt[(size_t)s * L + mLoc[m]] == 0) spread[s]--;
        nbCnt[(size_t)s * N + mNb[m]]--;
        // proc list
        vector<int>& v = procs[m]; int i = posIn[p];
        v[i] = v.back(); posIn[v[i]] = i; v.pop_back();
        asg[p] = -1;
        refreshMach(m);
    }
    void insert(int p, int m) {
        int s = pSvc[p], o = orig[p];
        const int* rq = &req[(size_t)p * R];
        ll* u = &used[(size_t)m * R];
        for (int r = 0; r < R; ++r) u[r] += rq[r];
        if (m != o) {
            ll* g = &trs[(size_t)o * R];
            for (int r = 0; r < R; ++r) if (isT[r]) g[r] += rq[r];
            sumPmc += pmcost[p]; incMoved(s); sumPen += penW[p];
        }
        sumMmc += mmc[(size_t)o * M + m];
        bits[(size_t)s * W + (m >> 6)] |= (1ULL << (m & 63));
        if (locCnt[(size_t)s * L + mLoc[m]]++ == 0) spread[s]++;
        nbCnt[(size_t)s * N + mNb[m]]++;
        posIn[p] = (int)procs[m].size(); procs[m].push_back(p);
        asg[p] = m;
        refreshMach(m);
    }
    inline bool hasSvc(int s, int m) const { return (bits[(size_t)s * W + (m >> 6)] >> (m & 63)) & 1ULL; }

    // p unplaced: capacity + conflict for inserting at m (incl. ghost at orig)
    bool canInsert(int p, int m) const {
        int s = pSvc[p];
        if (hasSvc(s, m)) return false;
        int o = orig[p];
        const int* rq = &req[(size_t)p * R];
        const ll* u = &used[(size_t)m * R];
        const ll* g = &trs[(size_t)m * R];
        const ll* c = &cap[(size_t)m * R];
        if (m == o) {
            for (int r = 0; r < R; ++r) if (u[r] + g[r] + rq[r] > c[r]) return false;
        } else {
            for (int r = 0; r < R; ++r) if (u[r] + g[r] + rq[r] > c[r]) return false;
            const ll* uo = &used[(size_t)o * R];
            const ll* go = &trs[(size_t)o * R];
            const ll* co = &cap[(size_t)o * R];
            for (int r = 0; r < R; ++r) if (isT[r] && uo[r] + go[r] + rq[r] > co[r]) return false;
        }
        return true;
    }

    void init(const vector<int>& a) {
        asg.assign(P, -1);
        used.assign((size_t)M * R, 0); trs.assign((size_t)M * R, 0);
        bits.assign((size_t)S * W, 0);
        locCnt.assign((size_t)S * L, 0); nbCnt.assign((size_t)S * N, 0);
        spread.assign(S, 0); moved.assign(S, 0); hist.assign(P + 2, 0); hist[0] = S; maxMoved = 0;
        mcost.assign(M, 0); sumMach = sumPmc = sumMmc = 0; sumPen = 0;
        procs.assign(M, {}); posIn.assign(P, 0);
        for (int m = 0; m < M; ++m) mcost[m] = machCost(m), sumMach += mcost[m];
        for (int p = 0; p < P; ++p) insert(p, a[p]);
    }
};

static State st;

// ---------------------------------------------------------------- full check
// From scratch: validity of every hard constraint + exact objective.
static bool fullCheck(const vector<int>& a, ll* costOut) {
    vector<ll> u((size_t)M * R, 0), g((size_t)M * R, 0);
    for (int p = 0; p < P; ++p) {
        int m = a[p];
        if (m < 0 || m >= M) return false;
        for (int r = 0; r < R; ++r) {
            u[(size_t)m * R + r] += req[(size_t)p * R + r];
            if (isT[r] && m != orig[p]) g[(size_t)orig[p] * R + r] += req[(size_t)p * R + r];
        }
    }
    for (size_t i = 0; i < (size_t)M * R; ++i) if (u[i] + g[i] > cap[i]) return false;
    vector<int> moved(S, 0);
    ll pm = 0, mm = 0;
    for (int s = 0; s < S; ++s) {
        vector<int> ms, ls;
        for (int p : svcProcs[s]) { ms.push_back(a[p]); ls.push_back(mLoc[a[p]]); }
        std::sort(ms.begin(), ms.end());
        for (size_t i = 1; i < ms.size(); ++i) if (ms[i] == ms[i - 1]) return false;
        std::sort(ls.begin(), ls.end());
        int spr = (int)(std::unique(ls.begin(), ls.end()) - ls.begin());
        if (spr < spreadMin[s]) return false;
    }
    vector<char> present((size_t)S * N, 0);
    for (int p = 0; p < P; ++p) present[(size_t)pSvc[p] * N + mNb[a[p]]] = 1;
    for (int p = 0; p < P; ++p) {
        int s = pSvc[p], nb = mNb[a[p]];
        for (int t : deps[s]) if (!present[(size_t)t * N + nb]) return false;
    }
    for (int p = 0; p < P; ++p) {
        if (a[p] != orig[p]) { pm += pmcost[p]; moved[pSvc[p]]++; }
        mm += mmc[(size_t)orig[p] * M + a[p]];
    }
    ll c = 0;
    for (int m = 0; m < M; ++m) {
        const ll* uu = &u[(size_t)m * R];
        for (int r = 0; r < R; ++r) { ll o = uu[r] - safeC[(size_t)m * R + r]; if (o > 0) c += loadW[r] * o; }
        for (int b = 0; b < NB; ++b) {
            ll t = bT[b] * (cap[(size_t)m * R + bR1[b]] - uu[bR1[b]]) - (cap[(size_t)m * R + bR2[b]] - uu[bR2[b]]);
            if (t > 0) c += bW[b] * t;
        }
    }
    int mx = 0; for (int s = 0; s < S; ++s) mx = std::max(mx, moved[s]);
    c += wPMC * pm + wSMC * mx + wMMC * mm;
    *costOut = c;
    return true;
}

// ---------------------------------------------------------------- output
static int outFd = -1, outWidth = 1;
static vector<char> outBuf;
static ll writtenCost = -1;
static double lastWrite = -1;
static void writeAssignment(const vector<int>& a) {
    // fixed width: every token is right-aligned in outWidth chars + one space;
    // the file size never changes, so one pwrite fully replaces it.
    outBuf.assign((size_t)P * (outWidth + 1) + 1, ' ');
    for (int p = 0; p < P; ++p) {
        int v = a[p]; char* e = &outBuf[(size_t)p * (outWidth + 1) + outWidth - 1];
        do { *e-- = char('0' + v % 10); v /= 10; } while (v);
    }
    outBuf.back() = '\n';
    size_t off = 0;
    while (off < outBuf.size()) {
        ssize_t k = pwrite(outFd, outBuf.data() + off, outBuf.size() - off, off);
        if (k <= 0) break;
        off += k;
    }
}
static vector<int> bestAsg;
static ll bestCost;
static bool bestIsCur = false;   // the best solution equals the current state
// Call after any accepted change.
static inline void noteState() {
    if (st.total() < bestCost) { bestCost = st.total(); bestIsCur = true; }
}
// Call before a change that may worsen the current state.
static inline void beforeWorsen() {
    if (bestIsCur) { bestAsg = st.asg; bestIsCur = false; }
}
// Record st as best if better; write if enough time passed (or force).
static double lastTrace = 0;
static void saveBest(bool force) {
    noteState();
    if (TRACE && elapsed() - lastTrace > 5.0) { lastTrace = elapsed(); fprintf(stderr, "trace %.1fs best %lld cur %lld\n", elapsed(), bestCost, st.total()); }
    if (bestCost != writtenCost && (force || elapsed() - lastWrite > 3.0)) {
        if (bestIsCur) { bestAsg = st.asg; bestIsCur = false; }
        ll c = -1;
        if (fullCheck(bestAsg, &c) && c == bestCost) {
            writeAssignment(bestAsg); writtenCost = bestCost;
        } else {
            fprintf(stderr, "INTERNAL: full check mismatch (%lld vs %lld)\n", c, bestCost);
        }
        lastWrite = elapsed();
    }
}

// ---------------------------------------------------------------- moves
// Shift delta (no apply). Returns false if infeasible.
static bool shiftEval(int p, int v, ll* d) {
    State& s0 = st;
    int u = s0.asg[p], s = pSvc[p], o = orig[p];
    if (u == v || s0.hasSvc(s, v)) return false;
    const int* rq = &req[(size_t)p * R];
    const ll* uv = &s0.used[(size_t)v * R];
    const ll* gv = &s0.trs[(size_t)v * R];
    const ll* cv = &cap[(size_t)v * R];
    if (v == o) {
        for (int r = 0; r < R; ++r) if (uv[r] + gv[r] + (isT[r] ? 0 : rq[r]) > cv[r]) return false;
    } else {
        for (int r = 0; r < R; ++r) if (uv[r] + gv[r] + rq[r] > cv[r]) return false;
        if (u == o) { /* ghost on u: used drops by rq, ghost rises by rq on T -> fine */ }
        // ghost at o already counted when p was moved (u != o) or newly added at u==o (net 0)
    }
    int lu = mLoc[u], lv = mLoc[v];
    if (lu != lv) {
        int spr = s0.spread[s] - (s0.locCnt[(size_t)s * L + lu] == 1) + (s0.locCnt[(size_t)s * L + lv] == 0);
        if (spr < spreadMin[s]) return false;
    }
    int nu = mNb[u], nv = mNb[v];
    if (nu != nv) {
        for (int t : deps[s]) if (s0.nbCnt[(size_t)t * N + nv] == 0) return false;
        if (s0.nbCnt[(size_t)s * N + nu] == 1)
            for (int w : rdeps[s]) if (s0.nbCnt[(size_t)w * N + nu] > 0) return false;
    }
    // cost
    ll before = s0.mcost[u] + s0.mcost[v];
    ll after = 0;
    {
        ll tmp[MAXR];
        const ll* uu = &s0.used[(size_t)u * R];
        for (int r = 0; r < R; ++r) tmp[r] = uu[r] - rq[r];
        const ll* sc = &safeC[(size_t)u * R]; const ll* cp = &cap[(size_t)u * R];
        for (int r = 0; r < R; ++r) { ll x = tmp[r] - sc[r]; if (x > 0) after += loadW[r] * x; }
        for (int b = 0; b < NB; ++b) { ll t = bT[b] * (cp[bR1[b]] - tmp[bR1[b]]) - (cp[bR2[b]] - tmp[bR2[b]]); if (t > 0) after += bW[b] * t; }
        for (int r = 0; r < R; ++r) tmp[r] = uv[r] + rq[r];
        sc = &safeC[(size_t)v * R];
        for (int r = 0; r < R; ++r) { ll x = tmp[r] - sc[r]; if (x > 0) after += loadW[r] * x; }
        for (int b = 0; b < NB; ++b) { ll t = bT[b] * (cv[bR1[b]] - tmp[bR1[b]]) - (cv[bR2[b]] - tmp[bR2[b]]); if (t > 0) after += bW[b] * t; }
    }
    ll dd = after - before;
    dd += wMMC * (ll)(mmc[(size_t)o * M + v] - mmc[(size_t)o * M + u]);
    if (u == o) {
        dd += wPMC * pmcost[p];
        int nm = s0.moved[s] + 1;
        if (nm > s0.maxMoved) dd += wSMC;
    } else if (v == o) {
        dd -= wPMC * pmcost[p];
        if (s0.moved[s] == s0.maxMoved && s0.hist[s0.maxMoved] == 1) dd -= wSMC;
    }
    *d = dd;
    return true;
}

static inline void doShift(int p, int v) { st.remove(p); st.insert(p, v); }

// Generic validity check of spread/deps after a compound move of procs `mv`
// (their old machines in `from`). Capacity/conflict were checked at insert.
static bool compoundOK(const int* mv, const int* from, int k) {
    for (int i = 0; i < k; ++i) {
        int p = mv[i], s = pSvc[p];
        if (st.spread[s] < spreadMin[s]) return false;
        int nv = mNb[st.asg[p]];
        for (int t : deps[s]) if (st.nbCnt[(size_t)t * N + nv] == 0) return false;
        int nu = mNb[from[i]];
        if (st.nbCnt[(size_t)s * N + nu] == 0)
            for (int w : rdeps[s]) if (st.nbCnt[(size_t)w * N + nu] > 0) return false;
    }
    return true;
}

// Swap p and q (different machines). Applies if accepted by `accept(delta)`.
template <class F>
static bool trySwap(int p, int q, F accept) {
    int u = st.asg[p], v = st.asg[q];
    if (u == v) return false;
    int sp = pSvc[p], sq = pSvc[q];
    if (sp != sq && (st.hasSvc(sp, v) || st.hasSvc(sq, u))) return false;
    ll before = st.total();
    st.remove(p); st.remove(q);
    bool ok = st.canInsert(p, v);
    if (ok) { st.insert(p, v); ok = st.canInsert(q, u); if (ok) st.insert(q, u); else st.remove(p); }
    if (ok) {
        int mv[2] = {p, q}, fr[2] = {u, v};
        if (compoundOK(mv, fr, 2) && accept(st.total() - before)) return true;
        st.remove(p); st.remove(q);
    }
    st.insert(p, u); st.insert(q, v);
    return false;
}

// ---------------------------------------------------------------- penalty
static double PEN_L = 0.5, PEN_HOLD = 0.2, PEN_END = 0.5, PEN_GATE = 10.0;
static double curLambda = -1;
static void setLambda(double lam) {
    if (lam == curLambda) return;
    if (getenv("MR_VERBOSE")) fprintf(stderr, "lambda %.2f at %.2fs total %lld mach %lld\n", lam, elapsed(), st.total(), st.sumMach);
    curLambda = lam;
    ll s = 0;
    for (int p = 0; p < P; ++p) {
        penW[p] = (ll)(lam * (double)penBase[p]);
        if (st.asg[p] >= 0 && st.asg[p] != orig[p]) s += penW[p];
    }
    st.sumPen = s;
}
// progress in [0,1]: share of the time (or work) budget used
static double progressFrac(double startT, double until, double workDone) {
    if (WORK > 0) return std::min(1.0, workDone / (double)WORK);
    return std::min(1.0, (elapsed() - startT) / std::max(1e-3, until - startT));
}
static void updateLambda(double frac) {
    double lam = PEN_L;
    if (frac > PEN_HOLD) lam = frac >= PEN_END ? 0.0 : PEN_L * (PEN_END - frac) / (PEN_END - PEN_HOLD);
    // the penalty only steers load reduction; once load/balance no longer dominate the
    // move costs it would distort the real objective, so it is switched off
    ll moveC = wPMC * st.sumPmc + wSMC * st.maxMoved + wMMC * st.sumMmc;
    if (st.sumMach < PEN_GATE * moveC) lam = 0;
    lam = std::floor(lam * 100.0 + 0.5) / 100.0;   // change rarely (each change is O(P))
    setLambda(lam);
}

// ---------------------------------------------------------------- local search
// Best-improvement shift over all (or sampled) machines for each process.
static ll shiftDescent(double until) {
    ll gain = 0;
    vector<int> order(P);
    for (int i = 0; i < P; ++i) order[i] = i;
    for (int pass = 0; pass < (WORK > 0 ? 3 : 50) && (WORK > 0 || elapsed() < until); ++pass) {
        for (int i = P - 1; i > 0; --i) std::swap(order[i], order[rng.below(i + 1)]);
        ll passGain = 0;
        for (int idx = 0; idx < P; ++idx) {
            if (WORK == 0 && (idx & 255) == 0 && elapsed() > until) break;
            int p = order[idx];
            ll bd = 0, bdTrue = 0; int bv = -1;
            int cand = M <= 200 ? M : 200;
            for (int c = 0; c < cand; ++c) {
                int v = (cand == M) ? c : rng.below(M);
                ll d;
                if (shiftEval(p, v, &d)) {
                    ll dp = d + (v != orig[p] ? penW[p] : 0) - (st.asg[p] != orig[p] ? penW[p] : 0);
                    if (dp < bd) { bd = dp; bv = v; bdTrue = d; }
                }
            }
            if (bv >= 0) { if (bdTrue > 0) beforeWorsen(); doShift(p, bv); noteState(); passGain -= bd; }
        }
        gain += passGain;
        saveBest(false);
        if (passGain == 0) break;
    }
    return gain;
}

// Descent restricted to machines with zero move cost from the process's initial machine
// (typically its own location): rebalances locally before any costly move is considered.
static vector<vector<int>> zeroLoc;  // [M]
static ll shiftDescentLocal(double until) {
    zeroLoc.assign(M, {});
    for (int m = 0; m < M; ++m)
        for (int m2 = 0; m2 < M; ++m2)
            if (m2 != m && mmc[(size_t)m * M + m2] == 0) zeroLoc[m].push_back(m2);
    ll gain = 0;
    vector<int> order(P);
    for (int i = 0; i < P; ++i) order[i] = i;
    for (int pass = 0; pass < 50 && elapsed() < until; ++pass) {
        for (int i = P - 1; i > 0; --i) std::swap(order[i], order[rng.below(i + 1)]);
        ll passGain = 0;
        for (int idx = 0; idx < P; ++idx) {
            if ((idx & 255) == 0 && elapsed() > until) break;
            int p = order[idx];
            const vector<int>& zl = zeroLoc[orig[p]];
            if (zl.empty() || zl.size() > 64) continue;   // same cap as P0041's zeroCost lists
            ll bd = 0, bdTrue = 0; int bv = -1;
            for (int v : zl) {
                ll d;
                if (shiftEval(p, v, &d)) {
                    ll dp = d + (v != orig[p] ? penW[p] : 0) - (st.asg[p] != orig[p] ? penW[p] : 0);
                    if (dp < bd) { bd = dp; bv = v; bdTrue = d; }
                }
            }
            if (bv >= 0) { if (bdTrue > 0) beforeWorsen(); doShift(p, bv); noteState(); passGain -= bd; }
        }
        gain += passGain;
        saveBest(false);
        if (passGain == 0) break;
    }
    return gain;
}

// ---------------------------------------------------------------- LNS (B&B)
struct Sub {
    vector<int> machs;            // k machines
    vector<int> ps;               // n processes (removed during search)
    vector<int> from;             // their machines before
    vector<int> best;             // best machine per process
    vector<ll> rem;               // [(n+1)*R] suffix sums of requirements
    ll bestTotal;
    ll nodes, nodeLimit;
};
static Sub sub;
static vector<double> pSz;        // normalized process size
static vector<vector<int>> cheapest;  // [M] up to 16 machines with the lowest move cost from m

// Lower bound on the final total when ps[d..] are still unplaced.
// Outside the k machines nothing changes. On the k machines, per resource r:
// final overload >= current overload + max(0, remaining demand - current slack)
// (every unit lands either in slack below safety capacity or in overload).
// Balance costs on the k machines are bounded below by 0; move costs of the
// unplaced processes and the service-move max are bounded below by their
// current (partial) values.
static ll lbPartial(int d) {
    ll t = st.total();
    const ll* A = &sub.rem[(size_t)d * R];
    ll lb = 0;
    for (int r = 0; r < R; ++r) {
        ll over = 0, slack = 0;
        for (int m : sub.machs) {
            ll x = st.used[(size_t)m * R + r] - safeC[(size_t)m * R + r];
            if (x > 0) over += x; else slack -= x;
        }
        ll extra = A[r] - slack;
        lb += loadW[r] * (over + (extra > 0 ? extra : 0));
    }
    for (int m : sub.machs) t -= st.mcost[m];
    return t + lb;
}

static void dfs(int d) {
    if (++sub.nodes > sub.nodeLimit) return;
    int n = (int)sub.ps.size();
    if (d == n) {
        ll t = st.total();
        if (t < sub.bestTotal) {
            if (compoundOK(sub.ps.data(), sub.from.data(), n)) {
                sub.bestTotal = t;
                for (int i = 0; i < n; ++i) sub.best[i] = st.asg[sub.ps[i]];
            }
        }
        return;
    }
    if (lbPartial(d) >= sub.bestTotal) return;
    int p = sub.ps[d];
    int k = (int)sub.machs.size();
    std::pair<ll, int> opts[MAXK]; int no = 0;
    for (int j = 0; j < k; ++j) {
        int m = sub.machs[j];
        if (!st.canInsert(p, m)) continue;
        ll t0 = st.total();
        st.insert(p, m);
        ll dlt = st.total() - t0;
        st.remove(p);
        opts[no++] = {dlt, m};
    }
    std::sort(opts, opts + no);
    for (int i = 0; i < no; ++i) {
        st.insert(p, opts[i].second);
        dfs(d + 1);
        st.remove(p);
        if (sub.nodes > sub.nodeLimit) return;
    }
}

// Solve one subproblem; returns improvement (>=0). Applies the best found.
static ll solveSub() {
    int n = (int)sub.ps.size();
    sub.from.resize(n); sub.best.resize(n);
    sub.rem.assign((size_t)(n + 1) * R, 0);
    for (int i = n - 1; i >= 0; --i)
        for (int r = 0; r < R; ++r)
            sub.rem[(size_t)i * R + r] = sub.rem[(size_t)(i + 1) * R + r] + req[(size_t)sub.ps[i] * R + r];
    ll before = st.total();
    for (int i = 0; i < n; ++i) { sub.from[i] = st.asg[sub.ps[i]]; sub.best[i] = sub.from[i]; }
    sub.bestTotal = before;
    for (int i = 0; i < n; ++i) st.remove(sub.ps[i]);
    sub.nodes = 0;
    dfs(0);
    for (int i = 0; i < n; ++i) st.insert(sub.ps[i], sub.best[i]);
    return before - st.total();
}

// Fast variant: the DFS works on local copies of the k machines' usage.
// Capacity (with transient ghosts) and conflicts are checked locally; the
// service-move max is tracked exactly on the global histogram; spread and
// dependencies are checked on the global state at improving leaves only.
struct FastSub {
    int k, n;
    vector<int> mj;            // machine ids
    vector<ll> lu, lg, lc, ls; // [k*R] usage, ghost, cap, safe
    vector<ll> mcLoc;          // [k] current local machine cost
    vector<ll> mvc;            // [n*k] move cost of process i on machine j (pmc+mmc)
    vector<int> origJ;         // [n] index of orig machine in K or -1
    vector<char> allowed;      // [n*k] conflict with fixed processes
    vector<int> sameSvcPrev;   // [n*n] flattened lists: earlier procs of same service
    vector<int> ssStart;       // [n+1]
    vector<int> at;            // [n] current j
    vector<int> bestAt;
    ll constPart, moveSum, bestLocal, nodes, limit;
    int forbid0 = -1;
    vector<ll> balD, balE;     // [(n+1)*NB] suffix: max decrease / net change of balance value
    vector<ll> overR, slackR;  // [R] sums over the k machines (maintained incrementally)
    vector<ll> balPos, balSum; // [NB]
    ll locSum = 0;
};
static FastSub fs;
static ll SIDEWAYS = 0;

static inline ll localCost(int j, const ll* u) {
    const ll* sc = &fs.ls[(size_t)j * R];
    const ll* cp = &fs.lc[(size_t)j * R];
    ll c = 0;
    for (int r = 0; r < R; ++r) { ll o = u[r] - sc[r]; if (o > 0) c += loadW[r] * o; }
    for (int b = 0; b < NB; ++b) {
        ll t = bT[b] * (cp[bR1[b]] - u[bR1[b]]) - (cp[bR2[b]] - u[bR2[b]]);
        if (t > 0) c += bW[b] * t;
    }
    return c;
}

static vector<int> unplCnt;   // [S] unplaced processes of each service in the current subproblem

// Leaf check of the dependency constraints (spread is enforced while placing).
// The global location / neighbourhood counters reflect the placed state.
static bool leafDepsOK() {
    int n = fs.n;
    for (int i = 0; i < n; ++i) {
        int p = sub.ps[i], s = pSvc[p];
        int nv = mNb[fs.mj[fs.at[i]]];
        for (int t : deps[s]) if (st.nbCnt[(size_t)t * N + nv] == 0) return false;
        int nu = mNb[sub.from[i]];
        if (st.nbCnt[(size_t)s * N + nu] == 0)
            for (int w : rdeps[s]) if (st.nbCnt[(size_t)w * N + nu] > 0) return false;
    }
    return true;
}

// add (sign=+1) or remove (-1) machine j's contribution to the incremental bound sums
static inline void machContrib(int j, int sign) {
    const ll* u = &fs.lu[(size_t)j * R];
    const ll* s = &fs.ls[(size_t)j * R];
    for (int r = 0; r < R; ++r) {
        ll x = u[r] - s[r];
        if (x > 0) fs.overR[r] += sign * x; else fs.slackR[r] -= sign * x;
    }
    const ll* c = &fs.lc[(size_t)j * R];
    for (int b = 0; b < NB; ++b) {
        ll x = bT[b] * (c[bR1[b]] - u[bR1[b]]) - (c[bR2[b]] - u[bR2[b]]);
        fs.balSum[b] += sign * x;
        if (x > 0) fs.balPos[b] += sign * x;
    }
    fs.locSum += sign * fs.mcLoc[j];
}

static void fdfs(int d) {
    if (++fs.nodes > fs.limit) return;
    int n = fs.n, k = fs.k;
    ll smc = wSMC * st.maxMoved;
    ll locSum = fs.locSum;
    if (d == n) {
        ll t = fs.constPart + locSum + fs.moveSum + smc;
        if (t < fs.bestLocal) {
            if (leafDepsOK()) {
                fs.bestLocal = t;
                fs.bestAt = fs.at;
            }
        }
        return;
    }
    // bound
    {
        const ll* A = &sub.rem[(size_t)d * R];
        ll lb = 0;
        for (int r = 0; r < R; ++r) {
            ll extra = A[r] - fs.slackR[r];
            lb += loadW[r] * (fs.overR[r] + (extra > 0 ? extra : 0));
        }
        for (int b = 0; b < NB; ++b) {
            ll lb1 = fs.balPos[b] - fs.balD[(size_t)d * NB + b];
            ll lb2 = fs.balSum[b] + fs.balE[(size_t)d * NB + b];
            ll v = std::max((ll)0, std::max(lb1, lb2));
            lb += bW[b] * v;
        }
        if (fs.constPart + lb + fs.moveSum + smc >= fs.bestLocal) return;
    }
    int p = sub.ps[d];
    const int* rq = &req[(size_t)p * R];
    int oj = fs.origJ[d];
    std::pair<ll, int> opts[MAXK]; int no = 0;
    ll tmp[MAXR];
    for (int j = 0; j < k; ++j) {
        if (!fs.allowed[(size_t)d * k + j]) continue;
        if (d == 0 && fs.forbid0 == fs.mj[j]) continue;
        bool conf = false;
        for (int q = fs.ssStart[d]; q < fs.ssStart[d + 1]; ++q) if (fs.at[fs.sameSvcPrev[q]] == j) { conf = true; break; }
        if (conf) continue;
        ll* u = &fs.lu[(size_t)j * R];
        const ll* g = &fs.lg[(size_t)j * R];
        const ll* c = &fs.lc[(size_t)j * R];
        bool ok = true;
        for (int r = 0; r < R; ++r) { tmp[r] = u[r] + rq[r]; if (tmp[r] + g[r] > c[r]) { ok = false; break; } }
        if (!ok) continue;
        if (oj >= 0 && oj != j) {
            const ll* uo = &fs.lu[(size_t)oj * R];
            const ll* go = &fs.lg[(size_t)oj * R];
            const ll* co = &fs.lc[(size_t)oj * R];
            for (int r = 0; r < R; ++r) if (isT[r] && uo[r] + go[r] + rq[r] > co[r]) { ok = false; break; }
            if (!ok) continue;
        }
        ll dl = localCost(j, tmp) - fs.mcLoc[j] + fs.mvc[(size_t)d * k + j];
        opts[no++] = {dl, j};
    }
    std::sort(opts, opts + no);
    int s = pSvc[p], o = orig[p];
    for (int i = 0; i < no; ++i) {
        int j = opts[i].second;
        ll* u = &fs.lu[(size_t)j * R];
        machContrib(j, -1);
        for (int r = 0; r < R; ++r) u[r] += rq[r];
        ll oldC = fs.mcLoc[j];
        fs.mcLoc[j] = localCost(j, u);
        machContrib(j, +1);
        bool mv = fs.mj[j] != o;
        if (mv) {
            st.incMoved(s);
            if (oj >= 0) { ll* g = &fs.lg[(size_t)oj * R]; for (int r = 0; r < R; ++r) if (isT[r]) g[r] += rq[r]; }
        }
        fs.moveSum += fs.mvc[(size_t)d * k + j];
        fs.at[d] = j;
        {
            int m = fs.mj[j];
            size_t li = (size_t)s * L + mLoc[m], ni = (size_t)s * N + mNb[m];
            if (st.locCnt[li]++ == 0) st.spread[s]++;
            st.nbCnt[ni]++;
            unplCnt[s]--;
            bool prune = st.spread[s] + unplCnt[s] < spreadMin[s];
            if (!prune) {
                int nv = mNb[m];
                for (int t : deps[s]) if (st.nbCnt[(size_t)t * N + nv] == 0 && unplCnt[t] == 0) { prune = true; break; }
            }
            if (!prune) fdfs(d + 1);
            unplCnt[s]++;
            st.nbCnt[ni]--;
            if (--st.locCnt[li] == 0) st.spread[s]--;
        }
        fs.at[d] = -1;
        fs.moveSum -= fs.mvc[(size_t)d * k + j];
        if (mv) {
            st.decMoved(s);
            if (oj >= 0) { ll* g = &fs.lg[(size_t)oj * R]; for (int r = 0; r < R; ++r) if (isT[r]) g[r] -= rq[r]; }
        }
        machContrib(j, -1);
        fs.mcLoc[j] = oldC;
        for (int r = 0; r < R; ++r) u[r] -= rq[r];
        machContrib(j, +1);
        if (fs.nodes > fs.limit) return;
    }
}

static ll solveSubFast(ll extra, bool forced) {
    int n = (int)sub.ps.size(), k = (int)sub.machs.size();
    fs.n = n; fs.k = k; fs.mj = sub.machs;
    sub.from.resize(n);
    sub.rem.assign((size_t)(n + 1) * R, 0);
    for (int i = n - 1; i >= 0; --i)
        for (int r = 0; r < R; ++r)
            sub.rem[(size_t)i * R + r] = sub.rem[(size_t)(i + 1) * R + r] + req[(size_t)sub.ps[i] * R + r];
    fs.balD.assign((size_t)(n + 1) * NB, 0); fs.balE.assign((size_t)(n + 1) * NB, 0);
    for (int i = n - 1; i >= 0; --i)
        for (int b = 0; b < NB; ++b) {
            ll a1 = req[(size_t)sub.ps[i] * R + bR1[b]], a2 = req[(size_t)sub.ps[i] * R + bR2[b]];
            ll dec = bT[b] * a1 - a2;
            fs.balD[(size_t)i * NB + b] = fs.balD[(size_t)(i + 1) * NB + b] + (dec > 0 ? dec : 0);
            fs.balE[(size_t)i * NB + b] = fs.balE[(size_t)(i + 1) * NB + b] - dec;
        }
    ll before = st.ptotal();
    for (int i = 0; i < n; ++i) sub.from[i] = st.asg[sub.ps[i]];
    for (int i = 0; i < n; ++i) st.remove(sub.ps[i]);
    // local copies
    fs.lu.resize((size_t)k * R); fs.lg.resize((size_t)k * R); fs.lc.resize((size_t)k * R); fs.ls.resize((size_t)k * R);
    fs.mcLoc.resize(k);
    ll mcK = 0;
    for (int j = 0; j < k; ++j) {
        int m = fs.mj[j];
        for (int r = 0; r < R; ++r) {
            fs.lu[(size_t)j * R + r] = st.used[(size_t)m * R + r];
            fs.lg[(size_t)j * R + r] = st.trs[(size_t)m * R + r];
            fs.lc[(size_t)j * R + r] = cap[(size_t)m * R + r];
            fs.ls[(size_t)j * R + r] = safeC[(size_t)m * R + r];
        }
        fs.mcLoc[j] = st.mcost[m];
        mcK += st.mcost[m];
    }
    fs.constPart = st.sumMach - mcK + wPMC * st.sumPmc + wMMC * st.sumMmc + st.sumPen;
    fs.mvc.resize((size_t)n * k); fs.allowed.resize((size_t)n * k); fs.origJ.assign(n, -1);
    fs.ssStart.assign(n + 1, 0); fs.sameSvcPrev.clear();
    for (int i = 0; i < n; ++i) {
        int p = sub.ps[i], o = orig[p], s = pSvc[p];
        for (int j = 0; j < k; ++j) {
            int m = fs.mj[j];
            if (m == o) fs.origJ[i] = j;
            fs.mvc[(size_t)i * k + j] = (m != o ? wPMC * pmcost[p] + penW[p] : 0) + wMMC * (ll)mmc[(size_t)o * M + m];
            fs.allowed[(size_t)i * k + j] = !st.hasSvc(s, m);
        }
        fs.ssStart[i] = (int)fs.sameSvcPrev.size();
        for (int q = 0; q < i; ++q) if (pSvc[sub.ps[q]] == s) fs.sameSvcPrev.push_back(q);
    }
    fs.ssStart[n] = (int)fs.sameSvcPrev.size();
    // fix ssStart (we filled start before pushing; recompute as prefix)
    {
        vector<int> st2(n + 1, 0); vector<int> lst;
        for (int i = 0; i < n; ++i) {
            st2[i] = (int)lst.size();
            for (int q = 0; q < i; ++q) if (pSvc[sub.ps[q]] == pSvc[sub.ps[i]]) lst.push_back(q);
        }
        st2[n] = (int)lst.size();
        fs.ssStart = st2; fs.sameSvcPrev = lst;
    }
    fs.at.assign(n, -1);
    fs.bestAt.clear();
    fs.overR.assign(R, 0); fs.slackR.assign(R, 0); fs.balPos.assign(NB, 0); fs.balSum.assign(NB, 0); fs.locSum = 0;
    for (int j = 0; j < k; ++j) machContrib(j, +1);
    if ((int)unplCnt.size() != S) unplCnt.assign(S, 0);
    for (int i = 0; i < n; ++i) unplCnt[pSvc[sub.ps[i]]]++;
    fs.moveSum = 0;
    fs.bestLocal = before + SIDEWAYS + extra;   // strict improvement (or SA threshold)
    fs.forbid0 = forced ? sub.from[0] : -1;
    fs.nodes = 0; fs.limit = sub.nodeLimit;
    fdfs(0);
    for (int i = 0; i < n; ++i) unplCnt[pSvc[sub.ps[i]]]--;
    sub.nodes = fs.nodes;
    if (!fs.bestAt.empty()) {
        // true-objective change = penalized change - penalty change
        ll penCh = 0;
        for (int i = 0; i < n; ++i) {
            int p = sub.ps[i];
            penCh += (fs.mj[fs.bestAt[i]] != orig[p] ? penW[p] : 0) - (sub.from[i] != orig[p] ? penW[p] : 0);
        }
        if (fs.bestLocal - before - penCh > 0 && bestIsCur) {
            // the current (= best) solution has the subproblem's processes on their old machines
            bestAsg = st.asg;
            for (int i = 0; i < n; ++i) bestAsg[sub.ps[i]] = sub.from[i];
            bestIsCur = false;
        }
        for (int i = 0; i < n; ++i) st.insert(sub.ps[i], fs.mj[fs.bestAt[i]]);
    } else {
        for (int i = 0; i < n; ++i) st.insert(sub.ps[i], sub.from[i]);
    }
    return before - st.ptotal();
}

static ll lnsIters = 0, lnsImpr = 0, lnsCut = 0, lnsNodes = 0;
static int FAST = 1;
static double HOME_P = 0.5;
static int HOME_ADAPT = 1;
static double modeGain[4] = {0, 0, 0, 0}, modeWork[4] = {0, 0, 0, 0};   // random, home, location repair (P0041), consolidation (P0039)
// Location-repair subproblems: seed = a process moved to a machine with a
// positive move cost from its initial machine; partners = machines with zero
// move cost from that initial machine (its location on the b/x instances), so
// the branch and bound can make room there and take the process back.
static double LOC_P = 0.2;
static int LOC_ADAPT = 1;
static vector<vector<int>> zeroCost;  // [M] machines m2 != m with mmc[m][m2] == 0 (at most 64)
static double IMPORT_UNDO = 0.0;   // set in main: 0.5 on flat instances whose aggregate load bound is positive
static vector<int> xMoved;            // processes on a machine with positive move cost from their initial one
static double CONS_P = 0.15, IMPORT_P = 0.5; static int CONS_ADAPT = 1;
static ll consIters = 0, consImpr = 0;
static double armGain[MAXK * 3] = {0}, armWork[MAXK * 3] = {0};
static int SIZE_ADAPT = getenv("MR_SIZEADAPT") ? atoi(getenv("MR_SIZEADAPT")) : 1;
static int DEBUG = getenv("MR_DEBUG") ? 1 : 0;
static double SA_T = 0, SA_T1 = 0, SA_Q = 0.1;
static ll saTried = 0, saAcc = 0;
static int LNS_K = 6, LNS_N = 30, LNS_NODES = 20000, LNS_SEL = 0;
// Export consolidation subproblem (near-zero regime). When the load can be
// removed, the cost is dominated by machine move costs of processes moved to
// expensive (other-location) machines. A location whose total load exceeds its
// total safety capacity must export some processes; exporting a few big ones
// is cheaper than many small ones. Subproblem: 1-3 processes of one initial
// location that sit on machines with nonzero move cost from their initial
// machine, their current machines, their initial machines and machines with
// zero move cost from the first one's initial machine; the released set is
// these processes plus the biggest of a few sampled processes of each
// zero-cost machine, filled up with random processes of the chosen machines.
static double CONSOL_P = 0.5;
static ll consolImpr = 0; static double consolGain = 0, consolWork = 0;
// Rebuild the lists of processes on nonzero-move-cost machines, by initial
// location; returns how many there are.
static ll consolRefresh(vector<vector<int>>& crossByLoc) {
    crossByLoc.assign(L, {});
    ll n = 0;
    for (int p = 0; p < P; ++p)
        if (mmc[(size_t)orig[p] * M + st.asg[p]] > 0) { crossByLoc[mLoc[orig[p]]].push_back(p); ++n; }
    return n;
}
static bool consolSub(vector<vector<int>>& crossByLoc) {
    int l = rng.below(L), tries = 0;
    while (crossByLoc[l].empty() && tries++ < 16) l = rng.below(L);
    const vector<int>& CL = crossByLoc[l];
    if (CL.empty()) return false;
    int ns = 1 + rng.below(3), home = -1;
    for (int t = 0; t < ns; ++t) {
        int p = CL[rng.below((int)CL.size())];
        if (st.asg[p] < 0 || mmc[(size_t)orig[p] * M + st.asg[p]] == 0) continue;
        if (std::find(sub.ps.begin(), sub.ps.end(), p) != sub.ps.end()) continue;
        if (home < 0) home = orig[p];
        sub.ps.push_back(p);
        for (int m : {st.asg[p], orig[p]})
            if ((int)sub.machs.size() < LNS_K && std::find(sub.machs.begin(), sub.machs.end(), m) == sub.machs.end()) sub.machs.push_back(m);
    }
    if (home < 0) { sub.ps.clear(); sub.machs.clear(); return false; }
    vector<int> zero;
    zero.push_back(home);
    for (int m : cheapest[home]) if (mmc[(size_t)home * M + m] == 0) zero.push_back(m);
    for (int t = 0; t < 8 && (int)sub.machs.size() < LNS_K; ++t) {
        int m = zero[rng.below((int)zero.size())];
        if (std::find(sub.machs.begin(), sub.machs.end(), m) == sub.machs.end()) sub.machs.push_back(m);
    }
    if (sub.machs.size() < 2) { sub.ps.clear(); sub.machs.clear(); return false; }
    // target size of the released set (never below the seeds already chosen)
    int n = std::max((int)sub.ps.size(), 2 + rng.below(std::max(1, LNS_N - 1)));
    for (int m : sub.machs) {
        if (mmc[(size_t)home * M + m] != 0) continue;
        const vector<int>& pl = st.procs[m];
        int big = -1; double bs = -1;
        for (int t = 0; t < 8 && !pl.empty(); ++t) {
            int q = pl[rng.below((int)pl.size())];
            if (pSz[q] > bs && std::find(sub.ps.begin(), sub.ps.end(), q) == sub.ps.end()) { bs = pSz[q]; big = q; }
        }
        if (big >= 0 && (int)sub.ps.size() < n) sub.ps.push_back(big);
    }
    vector<int> pool;
    for (int m : sub.machs) for (int q : st.procs[m]) if (std::find(sub.ps.begin(), sub.ps.end(), q) == sub.ps.end()) pool.push_back(q);
    while ((int)sub.ps.size() < n && !pool.empty()) {
        int i = rng.below((int)pool.size());
        sub.ps.push_back(pool[i]); pool[i] = pool.back(); pool.pop_back();
    }
    std::sort(sub.ps.begin(), sub.ps.end(), [](int a, int b) { return pSz[a] > pSz[b]; });
    sub.nodeLimit = LNS_NODES;
    return true;
}

static void lnsLoop(double until) {
    vector<int> pool;
    if (const char* e = getenv("MR_K")) LNS_K = atoi(e);
    if (const char* e = getenv("MR_N")) LNS_N = atoi(e);
    if (const char* e = getenv("MR_NODES")) LNS_NODES = atoi(e);
    if (const char* e = getenv("MR_SEL")) LNS_SEL = atoi(e);
    LNS_K = std::max(2, std::min(LNS_K, MAXK));
    LNS_N = std::max(2, LNS_N);
    if (const char* e = getenv("MR_FAST")) FAST = atoi(e);
    if (const char* e = getenv("MR_HOME")) { HOME_P = atof(e); HOME_ADAPT = 0; }
    if (const char* e = getenv("MR_LOC")) { LOC_P = atof(e); LOC_ADAPT = 0; }
    if (const char* e = getenv("MR_UNDO")) IMPORT_UNDO = atof(e);   // development override
    if (const char* e = getenv("MR_CONSP")) { CONS_P = atof(e); CONS_ADAPT = 0; }
    if (const char* e = getenv("MR_IMPP")) IMPORT_P = atof(e);
    // machines per location; cross-location exports (by initial location) and imports
    // (by current location), rebuilt once per batch of subproblems
    vector<vector<int>> locMach(L), exports(L), imports(L);
    for (int m = 0; m < M; ++m) locMach[mLoc[m]].push_back(m);
    if (const char* e = getenv("MR_SAT")) SA_T = atof(e);
    SA_T1 = SA_T * 0.01;
    if (const char* e = getenv("MR_SAT1")) SA_T1 = atof(e);
    if (const char* e = getenv("MR_SAQ")) SA_Q = atof(e);
    double saStart = elapsed();
    if (const char* e = getenv("MR_SIDE")) SIDEWAYS = atoi(e);
    double lnsStart = elapsed();
    if (const char* e = getenv("MR_CONSOL")) CONSOL_P = atof(e);
    vector<vector<int>> crossByLoc;
    ll crossBuilt = -1000000, crossCount = 0;
    while (WORK > 0 ? (lnsNodes + 50 * lnsIters < WORK) : (elapsed() < until)) {
        updateLambda(progressFrac(lnsStart, until, (double)(lnsNodes + 50 * lnsIters)));
        // Export consolidation is only used once machine (load + balance) costs
        // no longer exceed the move costs, i.e. when move costs decide the result.
        bool consolOn = CONSOL_P > 0 && st.sumMach <= wPMC * st.sumPmc + wSMC * st.maxMoved + wMMC * st.sumMmc;
        if (consolOn && lnsIters - crossBuilt >= 256) { crossBuilt = lnsIters; crossCount = consolRefresh(crossByLoc); }
        if (crossCount == 0) consolOn = false;
        if (LOC_P > 0) {
            xMoved.clear();
            for (int p = 0; p < P; ++p)
                if (st.asg[p] != orig[p] && mmc[(size_t)orig[p] * M + st.asg[p]] > 0 && !zeroCost[orig[p]].empty()) xMoved.push_back(p);
        }
        int nExports = 0;
        if (CONS_P > 0) {
            for (auto& v : exports) v.clear();
            for (auto& v : imports) v.clear();
            for (int p = 0; p < P; ++p)
                if (st.asg[p] >= 0 && mLoc[st.asg[p]] != mLoc[orig[p]]) {
                    exports[mLoc[orig[p]]].push_back(p); imports[mLoc[st.asg[p]]].push_back(p); ++nExports;
                }
        }
        for (int rep = 0; rep < 64; ++rep) {
            ++lnsIters;
            sub.machs.clear(); sub.ps.clear();
            if (consolOn && rng.unif() < CONSOL_P && consolSub(crossByLoc)) {
                ll g = solveSubFast(0, false);
                noteState();
                if (DEBUG && g != 0) {
                    ll c = -1;
                    if (!fullCheck(st.asg, &c) || c != st.total()) { fprintf(stderr, "DEBUG: invalid state after consolidation (%lld vs %lld)\n", c, st.total()); exit(3); }
                }
                lnsNodes += sub.nodes;
                consolWork += (double)sub.nodes + 50.0;
                if (g > 0) { ++lnsImpr; ++consolImpr; consolGain += (double)g; }
                if (sub.nodes > sub.nodeLimit) ++lnsCut;
                continue;
            }

            // machine choice: one costly machine (sampled) + partners
            int m0 = rng.below(M);
            if (LNS_SEL == 2) {
                // anchor = machine with most weighted slack below safety (best of 4)
                auto slackOf = [](int m) { ll s = 0; for (int r = 0; r < R; ++r) { ll x = safeC[(size_t)m * R + r] - st.used[(size_t)m * R + r]; if (x > 0) s += loadW[r] * x; } return s; };
                ll bs = slackOf(m0);
                for (int t = 0; t < 3; ++t) { int m = rng.below(M); ll sv = slackOf(m); if (sv > bs) { bs = sv; m0 = m; } }
            } else
            for (int t = 0; t < 3; ++t) { int m = rng.below(M); if (st.mcost[m] > st.mcost[m0]) m0 = m; }
            sub.machs.push_back(m0);
            // adaptive subproblem size: arm = (machines k, process bucket), chosen by gain per work
            int arm;
            {
                int nArms = (LNS_K - 1) * 3;
                if (!SIZE_ADAPT || rng.unif() < 0.2) arm = rng.below(nArms);
                else {
                    double tot = 0, rate[MAXK * 3];
                    for (int a = 0; a < nArms; ++a) { rate[a] = (armGain[a] + 1.0) / (armWork[a] + 1000.0); tot += rate[a]; }
                    double x = rng.unif() * tot; arm = nArms - 1;
                    for (int a = 0; a < nArms; ++a) { x -= rate[a]; if (x <= 0) { arm = a; break; } }
                }
            }
            int kk = std::min(M, 2 + arm / 3);
            double ph = HOME_P;
            if (HOME_ADAPT) {
                double ra = (modeGain[0] + 1.0) / (modeWork[0] + 1000.0), rh = (modeGain[1] + 1.0) / (modeWork[1] + 1000.0);
                ph = std::min(0.8, std::max(0.05, rh / (ra + rh)));
            }
            // consolidation mode ("2-for-1"): two cross-location moves that share a location l
            // (exported from l, or imported into l) are forced into one subproblem with their
            // machines and machines of l / their origins, so that the B&B can undo both and move
            // a single larger process across instead
            int consP1 = -1, consP2 = -1;
            bool consImport = false;
            if (CONS_P > 0 && nExports >= 2) {
                double pc = CONS_P;
                if (CONS_ADAPT) {
                    double rb = (modeGain[0] + modeGain[1] + 1.0) / (modeWork[0] + modeWork[1] + 1000.0);
                    double rc = (modeGain[3] + 1.0) / (modeWork[3] + 1000.0);
                    pc = std::min(0.5, std::max(0.03, rc / (rb + rc)));
                }
                if (rng.unif() < pc) {
                    consImport = IMPORT_P > 0 && rng.unif() < IMPORT_P;
                    for (int t = 0; t < 8 && consP1 < 0; ++t) {
                        int l = mLoc[rng.below(M)];
                        const vector<int>& ex = consImport ? imports[l] : exports[l];
                        if (ex.size() < 2) continue;
                        int a = ex[rng.below((int)ex.size())], b = ex[rng.below((int)ex.size())];
                        if (a == b || st.asg[a] < 0 || st.asg[b] < 0) continue;
                        if (consImport ? (mLoc[st.asg[a]] != l || mLoc[st.asg[b]] != l || mLoc[orig[a]] == l || mLoc[orig[b]] == l)
                                       : (mLoc[st.asg[a]] == l || mLoc[st.asg[b]] == l)) continue;
                        consP1 = a; consP2 = b;
                    }
                }
            }
            bool consMode = consP1 >= 0;
            if (consMode && consImport) {
                sub.machs[0] = st.asg[consP1];
                if (st.asg[consP2] != sub.machs[0]) sub.machs.push_back(st.asg[consP2]);
                for (int x : {consP1, consP2}) {
                    const vector<int>& ch = cheapest[orig[x]];
                    int m = (ch.empty() || rng.below(2) == 0) ? orig[x] : ch[rng.below((int)ch.size())];
                    if ((int)sub.machs.size() < std::max(kk, 3) && std::find(sub.machs.begin(), sub.machs.end(), m) == sub.machs.end()) sub.machs.push_back(m);
                }
            } else if (consMode) {
                int l = mLoc[orig[consP1]];
                sub.machs[0] = st.asg[consP1];
                if (st.asg[consP2] != sub.machs[0]) sub.machs.push_back(st.asg[consP2]);
                int a = rng.below(2) ? orig[consP1] : locMach[l][rng.below((int)locMach[l].size())];
                if (std::find(sub.machs.begin(), sub.machs.end(), a) == sub.machs.end()) sub.machs.push_back(a);
                int o2 = orig[consP2];
                if ((int)sub.machs.size() < kk && std::find(sub.machs.begin(), sub.machs.end(), o2) == sub.machs.end()) sub.machs.push_back(o2);
            }
            bool homeMode = !consMode && ph > 0 && rng.unif() < ph;
            bool locMode = false;
            int qLoc = -1;
            if (!consMode && LOC_P > 0 && !xMoved.empty()) {
                double pl = LOC_P;
                if (LOC_ADAPT) {
                    double r0 = (modeGain[0] + 1.0) / (modeWork[0] + 1000.0), r1 = (modeGain[1] + 1.0) / (modeWork[1] + 1000.0);
                    double r2 = (modeGain[2] + 1.0) / (modeWork[2] + 1000.0);
                    pl = std::min(0.6, std::max(0.05, r2 / (r0 + r1 + r2)));
                }
                if (rng.unif() < pl) {
                    int q = xMoved[rng.below((int)xMoved.size())];
                    if (st.asg[q] != orig[q] && mmc[(size_t)orig[q] * M + st.asg[q]] > 0) { locMode = true; homeMode = false; qLoc = q; }
                }
            }
            if (locMode) {
                sub.machs[0] = st.asg[qLoc];
                if (orig[qLoc] != sub.machs[0]) sub.machs.push_back(orig[qLoc]);
                // import-undo variant: partners from the zero-cost group of the machine the process
                // sits on now (the importing location), so that location can rebalance internally
                // when the process goes back
                bool undo = IMPORT_UNDO > 0 && !zeroCost[st.asg[qLoc]].empty() && rng.unif() < IMPORT_UNDO;
                const vector<int>& z = undo ? zeroCost[st.asg[qLoc]] : zeroCost[orig[qLoc]];
                for (int t = 0; t < 64 && (int)sub.machs.size() < kk; ++t) {
                    int m = z[rng.below((int)z.size())];
                    if (std::find(sub.machs.begin(), sub.machs.end(), m) == sub.machs.end()) sub.machs.push_back(m);
                }
            }
            if (homeMode) {
                // seed: a moved process; its machine is the anchor, a cheap destination the first partner
                int q0 = -1;
                for (int t = 0; t < 64; ++t) { int q = rng.below(P); if (st.asg[q] != orig[q]) { q0 = q; break; } }
                if (q0 >= 0 && M > 1) {
                    sub.machs[0] = st.asg[q0];
                    const vector<int>& ch = cheapest[orig[q0]];
                    int m = (ch.empty() || rng.below(2) == 0) ? orig[q0] : ch[rng.below((int)ch.size())];
                    if (m != sub.machs[0]) sub.machs.push_back(m);
                }
            }
            while ((int)sub.machs.size() < kk) {
                int m = rng.below(M);
                if (consMode && !consImport && rng.below(2)) {
                    const vector<int>& lm = locMach[mLoc[orig[consP1]]];
                    m = lm[rng.below((int)lm.size())];   // a machine of l, or (else) a random one
                } else if (consMode) {
                } else
                if (homeMode) {
                    // origin machine of a moved process on one of the chosen machines
                    int mm = sub.machs[rng.below((int)sub.machs.size())];
                    const vector<int>& pl = st.procs[mm];
                    for (int t = 0; t < 4 && !pl.empty(); ++t) {
                        int q = pl[rng.below((int)pl.size())];
                        if (orig[q] != mm) {
                            const vector<int>& ch = cheapest[orig[q]];
                            m = (ch.empty() || rng.below(2) == 0) ? orig[q] : ch[rng.below((int)ch.size())];
                            break;
                        }
                    }
                } else
                if (LNS_SEL == 2) {
                    // partners overloaded where m0 has slack
                    ll bestScore = -1;
                    for (int t = 0; t < 3; ++t) {
                        int c = rng.below(M);
                        ll sc = 0;
                        for (int r = 0; r < R; ++r) {
                            ll sl = safeC[(size_t)m0 * R + r] - st.used[(size_t)m0 * R + r];
                            ll o = st.used[(size_t)c * R + r] - safeC[(size_t)c * R + r];
                            if (o > 0 && sl > 0) sc += loadW[r] * std::min(o, sl);
                        }
                        if (sc > bestScore) { bestScore = sc; m = c; }
                    }
                } else if (LNS_SEL == 1) {
                    // prefer partners with slack where m0 is overloaded (best of 3 samples)
                    ll bestScore = -1;
                    for (int t = 0; t < 3; ++t) {
                        int c = rng.below(M);
                        ll sc = 0;
                        for (int r = 0; r < R; ++r) {
                            ll o = st.used[(size_t)m0 * R + r] - safeC[(size_t)m0 * R + r];
                            ll sl = safeC[(size_t)c * R + r] - st.used[(size_t)c * R + r];
                            if (o > 0 && sl > 0) sc += loadW[r] * std::min(o, sl);
                        }
                        if (sc > bestScore) { bestScore = sc; m = c; }
                    }
                }
                if (std::find(sub.machs.begin(), sub.machs.end(), m) == sub.machs.end()) sub.machs.push_back(m);
            }
            pool.clear();
            for (int m : sub.machs) for (int p : st.procs[m]) pool.push_back(p);
            if (pool.empty()) continue;
            int nb = arm % 3;
            int nLo = 2 + nb * (LNS_N - 1) / 3, nHi = 2 + (nb + 1) * (LNS_N - 1) / 3;   // [nLo, nHi)
            int n = std::min((int)pool.size(), nLo + rng.below(std::max(1, nHi - nLo)));
            for (int i = 0; i < n; ++i) { int j = i + rng.below((int)pool.size() - i); std::swap(pool[i], pool[j]); }
            if (locMode) {
                for (int i = 0; i < (int)pool.size(); ++i) if (pool[i] == qLoc) { std::swap(pool[0], pool[i]); break; }
            }
            if (consMode) {
                // p1 and p2 first
                int cnt = 0;
                for (int i = 0; i < (int)pool.size() && cnt < 2; ++i)
                    if (pool[i] == consP1 || pool[i] == consP2) std::swap(pool[cnt++], pool[i]);
                if (n < 3) n = std::min((int)pool.size(), 3);
            } else
            if (homeMode) {
                // put up to n/2 moved processes of the chosen machines in front
                int lim = std::max(1, n / 2), cnt = 0;
                for (int i = 0; i < (int)pool.size() && cnt < lim; ++i)
                    if (st.asg[pool[i]] != orig[pool[i]]) std::swap(pool[cnt++], pool[i]);
            }
            sub.ps.assign(pool.begin(), pool.begin() + n);
            std::sort(sub.ps.begin(), sub.ps.end(), [](int a, int b) { return pSz[a] > pSz[b]; });
            sub.nodeLimit = LNS_NODES;
            ll g;
            if (SA_T > 0 && rng.unif() < SA_Q) {
                double T = SA_T * std::pow(SA_T1 / SA_T, std::min(1.0, (elapsed() - saStart) / std::max(1e-3, until - saStart)));
                ll thr = (ll)(-T * std::log(1.0 - rng.unif()));
                beforeWorsen();
                // the forced process: a random one moves first
                std::swap(sub.ps[0], sub.ps[rng.below((int)sub.ps.size())]);
                g = solveSubFast(thr, true);
                ++saTried; if (g != 0 || !fs.bestAt.empty()) ++saAcc;
            } else
                g = FAST ? solveSubFast(0, false) : solveSub();
            noteState();
            if (DEBUG && g != 0) {
                ll c = -1;
                if (!fullCheck(st.asg, &c) || c != st.total()) { fprintf(stderr, "DEBUG: invalid state after LNS (%lld vs %lld)\n", c, st.total()); exit(3); }
            }
            lnsNodes += sub.nodes;
            {
                int md = consMode ? 3 : (locMode ? 2 : (homeMode ? 1 : 0));
                if (consMode) { ++consIters; if (g > 0) ++consImpr; }
                modeGain[md] += (double)std::max((ll)0, g);
                modeWork[md] += (double)sub.nodes + 50.0;
                armGain[arm] += (double)std::max((ll)0, g);
                armWork[arm] += (double)sub.nodes + 50.0;
                if ((lnsIters & 4095) == 0) {
                    for (int t = 0; t < 4; ++t) { modeGain[t] *= 0.7; modeWork[t] *= 0.7; }
                    for (int a = 0; a < MAXK * 3; ++a) { armGain[a] *= 0.7; armWork[a] *= 0.7; }
                }
            }
            if (sub.nodes > sub.nodeLimit) ++lnsCut;
            if (g > 0) ++lnsImpr;
        }
        saveBest(false);
    }
}

// ---------------------------------------------------------------- SA (race-tuned)
// Simulated annealing over random shift / swap moves with exact deltas
// evaluated without applying (swapEval), used as an alternative to the LNS on
// instances where escaping deep basins matters (e.g. 12-resource instances
// with large processes). The temperature multiplier is chosen at run time by
// a race of short complete SA runs.

// Capacity of machine m when pIn arrives and qOut (on m) leaves.
static inline bool capSwapOK(int m, int pIn, int qOut) {
    const ll* u = &st.used[(size_t)m * R];
    const ll* g = &st.trs[(size_t)m * R];
    const ll* c = &cap[(size_t)m * R];
    const int* rp = &req[(size_t)pIn * R];
    const int* rq = &req[(size_t)qOut * R];
    bool homeP = (orig[pIn] == m), homeQ = (orig[qOut] == m);
    for (int r = 0; r < R; ++r) {
        ll e = u[r] + g[r];
        if (!(isT[r] && homeP)) e += rp[r];   // returning home: its ghost becomes real
        if (!(isT[r] && homeQ)) e -= rq[r];   // leaving home: it stays as a ghost
        if (e > c[r]) return false;
    }
    return true;
}
// Neighbourhood count of service x at n after s1 moves f1->t1 and s2 f2->t2.
static inline int nbAfter(int x, int n, int s1, int f1, int t1, int s2, int f2, int t2) {
    int c = st.nbCnt[(size_t)x * N + n];
    if (x == s1) { if (n == f1) c--; if (n == t1) c++; }
    if (x == s2) { if (n == f2) c--; if (n == t2) c++; }
    return c;
}
static bool depsOK2(int s1, int f1, int t1, int s2, int f2, int t2) {
    for (int k = 0; k < 2; ++k) {
        int x = k == 0 ? s1 : s2;
        int f = k == 0 ? f1 : f2, t = k == 0 ? t1 : t2;
        if (f == t) continue;
        for (int d : deps[x]) if (nbAfter(d, t, s1, f1, t1, s2, f2, t2) <= 0) return false;
        if (nbAfter(x, f, s1, f1, t1, s2, f2, t2) == 0)
            for (int w : rdeps[x]) if (nbAfter(w, f, s1, f1, t1, s2, f2, t2) > 0) return false;
    }
    return true;
}
static inline ll rowCost(int m, const ll* row) {
    const ll* sc = &safeC[(size_t)m * R];
    const ll* cp = &cap[(size_t)m * R];
    ll c = 0;
    for (int r = 0; r < R; ++r) { ll x = row[r] - sc[r]; if (x > 0) c += loadW[r] * x; }
    for (int b = 0; b < NB; ++b) { ll t = bT[b] * (cp[bR1[b]] - row[bR1[b]]) - (cp[bR2[b]] - row[bR2[b]]); if (t > 0) c += bW[b] * t; }
    return c;
}
// Exact delta of swapping p (on u) and q (on v); false if infeasible.
static bool swapEval(int p, int q, ll* d) {
    int u = st.asg[p], v = st.asg[q];
    if (u == v) return false;
    int sp = pSvc[p], sq = pSvc[q];
    if (sp != sq && (st.hasSvc(sp, v) || st.hasSvc(sq, u))) return false;
    if (!capSwapOK(v, p, q) || !capSwapOK(u, q, p)) return false;
    int lu = mLoc[u], lv = mLoc[v];
    if (sp != sq && lu != lv) {
        int spr = st.spread[sp] - (st.locCnt[(size_t)sp * L + lu] == 1) + (st.locCnt[(size_t)sp * L + lv] == 0);
        if (spr < spreadMin[sp]) return false;
        spr = st.spread[sq] - (st.locCnt[(size_t)sq * L + lv] == 1) + (st.locCnt[(size_t)sq * L + lu] == 0);
        if (spr < spreadMin[sq]) return false;
    }
    int nu = mNb[u], nv = mNb[v];
    if (sp != sq && nu != nv && !depsOK2(sp, nu, nv, sq, nv, nu)) return false;
    ll ru[MAXR], rv[MAXR];
    const int* rp = &req[(size_t)p * R];
    const int* rq = &req[(size_t)q * R];
    const ll* uu = &st.used[(size_t)u * R];
    const ll* uv = &st.used[(size_t)v * R];
    for (int r = 0; r < R; ++r) { ru[r] = uu[r] - rp[r] + rq[r]; rv[r] = uv[r] + rp[r] - rq[r]; }
    ll dd = rowCost(u, ru) + rowCost(v, rv) - st.mcost[u] - st.mcost[v];
    int op = orig[p], oq = orig[q];
    int dp = (v != op) - (u != op), dq = (u != oq) - (v != oq);
    dd += wPMC * (dp * pmcost[p] + dq * pmcost[q]);
    if (dp || dq) {
        int saveMax = st.maxMoved;
        // apply the moved-count changes to the histogram, read the max, undo
        auto bump = [](int s, int k) { while (k > 0) { st.incMoved(s); --k; } while (k < 0) { st.decMoved(s); ++k; } };
        bump(sp, dp); bump(sq, dq);
        int mx = st.maxMoved;
        bump(sq, -dq); bump(sp, -dp);
        st.maxMoved = saveMax;
        dd += wSMC * (ll)(mx - saveMax);
    }
    dd += wMMC * (ll)(mmc[(size_t)op * M + v] - mmc[(size_t)op * M + u] + mmc[(size_t)oq * M + u] - mmc[(size_t)oq * M + v]);
    *d = dd;
    return true;
}
static inline void doSwap(int p, int q) {
    int u = st.asg[p], v = st.asg[q];
    st.remove(p); st.remove(q); st.insert(p, v); st.insert(q, u);
}

static ll saIters = 0, saAccepted = 0;
// Move selection as in pool PR P0016: 90 % of the moves start from a process
// on a machine with positive cost; 30 % are swaps; a moved process targets its
// original machine (shift) or a partner there (swap) with probability 0.3;
// other swap partners come from a window of processes of similar normalised
// size (70 %) or from a random machine.
static double SA_FOCUS = 0.9, SA_SWAP = 0.3, SA_HOMEP = 0.3, SA_NEAR = 0.7;
static vector<int> bySize, rankOf;
static int sizeWin = 4;
static void buildSizeOrder() {
    bySize.resize(P); rankOf.resize(P);
    for (int p = 0; p < P; ++p) bySize[p] = p;
    std::sort(bySize.begin(), bySize.end(), [](int a, int b) { return pSz[a] < pSz[b]; });
    for (int i = 0; i < P; ++i) rankOf[bySize[i]] = i;
    sizeWin = std::max(4, P / 200);
}
// Runs SA from the current state over [now, tEnd], T geometric T0 -> T0*endRatio.
// Returns the lowest total cost seen during this run.
static ll saRun(double T0, double tEnd, double endRatio) {
    if (bySize.empty()) buildSizeOrder();
    double s0 = elapsed();
    double len = std::max(0.01, tEnd - s0);
    double T1 = std::max(1e-3, T0 * endRatio);
    double logRatio = std::log(T1 / T0);
    ll cur = st.total(), runBest = cur;
    vector<int> costly;
    ll it = 0;
    while (true) {
        double now = elapsed();
        if (now >= tEnd) break;
        double T = T0 * std::exp(logRatio * (now - s0) / len);
        for (int k = 0; k < 1024; ++k, ++it) {
            if ((it & 65535) == 0) {
                costly.clear();
                for (int m = 0; m < M; ++m) if (st.mcost[m] > 0 && !st.procs[m].empty()) costly.push_back(m);
            }
            ++saIters;
            int p;
            if (!costly.empty() && rng.unif() < SA_FOCUS) {
                int u = costly[rng.below((int)costly.size())];
                if (st.procs[u].empty()) continue;
                p = st.procs[u][rng.below((int)st.procs[u].size())];
            } else p = rng.below(P);
            bool moved = st.asg[p] != orig[p];
            ll d;
            if (rng.unif() < SA_SWAP) {
                int q;
                if (moved && rng.unif() < SA_HOMEP) {
                    const vector<int>& H = st.procs[orig[p]];
                    if (H.empty()) continue;
                    q = H[rng.below((int)H.size())];
                } else if (rng.unif() < SA_NEAR) {
                    int j = rankOf[p] + rng.below(2 * sizeWin + 1) - sizeWin;
                    if (j < 0) j = -j;
                    if (j >= P) j = 2 * P - 2 - j;
                    if (j < 0) j = 0;
                    q = bySize[j];
                } else {
                    const vector<int>& V = st.procs[rng.below(M)];
                    if (V.empty()) continue;
                    q = V[rng.below((int)V.size())];
                }
                if (!swapEval(p, q, &d)) continue;
                if (d > 0 && rng.unif() >= std::exp(-(double)d / T)) continue;
                if (d > 0) beforeWorsen();
                doSwap(p, q);
            } else {
                int v = (moved && rng.unif() < SA_HOMEP) ? orig[p] : rng.below(M);
                if (!shiftEval(p, v, &d)) continue;
                if (d > 0 && rng.unif() >= std::exp(-(double)d / T)) continue;
                if (d > 0) beforeWorsen();
                doShift(p, v);
            }
            ++saAccepted;
            cur += d;
            if (cur < runBest) { runBest = cur; noteState(); }
        }
        saveBest(false);
    }
    return runBest;
}

// ---------------------------------------------------------------- polish
// From the current (best) state: best-improvement shifts for every process
// (all machines, or 512 sampled when M > 512) and swaps of every moved
// process with the processes on its original machine; repeated until no
// improvement or `until`. Mostly removes unnecessary moves (move costs).
static void polish(double until) {
    fprintf(stderr, "polish start best=%lld t=%.1f\n", bestCost, elapsed());
    vector<int> order(P);
    for (int p = 0; p < P; ++p) order[p] = p;
    bool improved = true;
    int passes = 0;
    while (improved && elapsed() < until) {
        improved = false; ++passes;
        for (int i = P - 1; i > 0; --i) std::swap(order[i], order[rng.below(i + 1)]);
        for (int idx = 0; idx < P; ++idx) {
            if ((idx & 63) == 0 && elapsed() >= until) break;
            int p = order[idx];
            ll bd = 0; int bv = -1;
            int nCand = std::min(M, 512);
            for (int k = 0; k < nCand; ++k) {
                int v = (M <= 512) ? k : rng.below(M);
                ll d;
                if (shiftEval(p, v, &d) && d < bd) { bd = d; bv = v; }
            }
            if (bv < 0 && st.asg[p] != orig[p]) {
                ll d;
                if (shiftEval(p, orig[p], &d) && d < bd) { bd = d; bv = orig[p]; }
            }
            if (bv >= 0) { doShift(p, bv); noteState(); improved = true; }
        }
        for (int idx = 0; idx < P; ++idx) {
            if ((idx & 63) == 0 && elapsed() >= until) break;
            int p = order[idx];
            if (st.asg[p] == orig[p]) continue;
            const vector<int>& H = st.procs[orig[p]];
            if (H.empty()) continue;
            ll bd = 0; int bq = -1;
            int lim = std::min((int)H.size(), 4096);
            for (int k = 0; k < lim; ++k) {
                int q = (int)H.size() <= 4096 ? H[k] : H[rng.below((int)H.size())];
                ll d;
                if (swapEval(p, q, &d) && d < bd) { bd = d; bq = q; }
            }
            if (bq >= 0) { doSwap(p, bq); noteState(); improved = true; }
        }
        saveBest(false);
    }
    fprintf(stderr, "polish passes=%d best=%lld t=%.1f\n", passes, bestCost, elapsed());
}

// ---------------------------------------------------------------- main
int main(int argc, char** argv) {
    T0 = std::chrono::steady_clock::now();
    if (argc != 4) { fprintf(stderr, "usage: solver MODEL INITIAL OUTPUT\n"); return 1; }
    double budget = 300;
    if (const char* e = getenv("MR_INSTANCE_SECONDS")) budget = atof(e);
    else if (const char* e2 = getenv("MR_TIME_POOL")) budget = atof(e2);
    if (!(budget > 0)) budget = 300;
    STOP_AT = budget - std::max(8.0, 0.06 * budget);
    if (STOP_AT < budget * 0.5) STOP_AT = budget * 0.5;
    if (const char* e = getenv("MR_STOP_AT")) STOP_AT = std::min(STOP_AT, atof(e));
    if (const char* e = getenv("MR_SEED")) rng = Rng(atoll(e));

    // ---- parse
    {
        Reader fr(argv[1]);
        R = (int)fr.next();
        isT.resize(R); loadW.resize(R);
        for (int r = 0; r < R; ++r) { isT[r] = (char)fr.next(); loadW[r] = fr.next(); }
        M = (int)fr.next();
        cap.resize((size_t)M * R); safeC.resize((size_t)M * R);
        mLoc.resize(M); mNb.resize(M); mmc.resize((size_t)M * M);
        for (int m = 0; m < M; ++m) {
            mNb[m] = (int)fr.next(); mLoc[m] = (int)fr.next();
            for (int r = 0; r < R; ++r) cap[(size_t)m * R + r] = fr.next();
            for (int r = 0; r < R; ++r) safeC[(size_t)m * R + r] = fr.next();
            for (int m2 = 0; m2 < M; ++m2) mmc[(size_t)m * M + m2] = (int)fr.next();
        }
        S = (int)fr.next();
        spreadMin.resize(S); deps.assign(S, {}); rdeps.assign(S, {});
        for (int s = 0; s < S; ++s) {
            spreadMin[s] = (int)fr.next();
            int nd = (int)fr.next();
            for (int k = 0; k < nd; ++k) { int t = (int)fr.next(); if (t != s) deps[s].push_back(t); }
        }
        for (int s = 0; s < S; ++s) for (int t : deps[s]) rdeps[t].push_back(s);
        P = (int)fr.next();
        pSvc.resize(P); req.resize((size_t)P * R); pmcost.resize(P);
        for (int p = 0; p < P; ++p) {
            pSvc[p] = (int)fr.next();
            for (int r = 0; r < R; ++r) req[(size_t)p * R + r] = (int)fr.next();
            pmcost[p] = fr.next();
        }
        NB = (int)fr.next();
        bR1.resize(NB); bR2.resize(NB); bT.resize(NB); bW.resize(NB);
        for (int b = 0; b < NB; ++b) { bR1[b] = (int)fr.next(); bR2[b] = (int)fr.next(); bT[b] = fr.next(); bW[b] = fr.next(); }
        wPMC = fr.next(); wSMC = fr.next(); wMMC = fr.next();
    }
    {
        Reader fr(argv[2]);
        orig.resize(P);
        for (int p = 0; p < P; ++p) orig[p] = (int)fr.next();
    }
    L = 0; N = 0;
    for (int m = 0; m < M; ++m) { L = std::max(L, mLoc[m] + 1); N = std::max(N, mNb[m] + 1); }
    W = (M + 63) / 64;
    svcProcs.assign(S, {});
    for (int p = 0; p < P; ++p) svcProcs[pSvc[p]].push_back(p);

    {
        vector<double> capAvg(R, 0);
        for (int m = 0; m < M; ++m) for (int r = 0; r < R; ++r) capAvg[r] += (double)cap[(size_t)m * R + r] / M;
        pSz.assign(P, 0);
        for (int p = 0; p < P; ++p) for (int r = 0; r < R; ++r) pSz[p] += req[(size_t)p * R + r] / std::max(1.0, capAvg[r]);
    }
    {
        cheapest.assign(M, {});
        vector<std::pair<int, int>> row;
        for (int m = 0; m < M; ++m) {
            row.clear();
            for (int m2 = 0; m2 < M; ++m2) if (m2 != m) row.push_back({mmc[(size_t)m * M + m2], m2});
            int c = std::min((int)row.size(), 16);
            // ties on equal move cost go to lower machine ids ((cost, id) pair order)
            std::nth_element(row.begin(), row.begin() + c, row.end());
            for (int i = 0; i < c; ++i) cheapest[m].push_back(row[i].second);
        }
    }
    {
        zeroCost.assign(M, {});
        for (int m = 0; m < M; ++m) {
            for (int m2 = 0; m2 < M; ++m2) if (m2 != m && mmc[(size_t)m * M + m2] == 0) zeroCost[m].push_back(m2);
            // cap: with more than 64 partners the list is dropped and location repair is off for m
            if (zeroCost[m].size() > 64) zeroCost[m].clear();
        }
    }
    // ---- output: initial assignment first (always feasible)
    outFd = open(argv[3], O_WRONLY | O_CREAT, 0644);
    if (outFd < 0) { fprintf(stderr, "cannot open output\n"); return 1; }
    { int v = M - 1; outWidth = 1; while (v >= 10) { v /= 10; ++outWidth; } }
    if (ftruncate(outFd, 0) != 0) {}
    writeAssignment(orig);

    penBase.assign(P, 0); penW.assign(P, 0);
    for (int p = 0; p < P; ++p) for (int r = 0; r < R; ++r) if (isT[r]) penBase[p] += loadW[r] * req[(size_t)p * R + r];
    if (const char* e = getenv("MR_PEN")) PEN_L = atof(e);
    if (const char* e = getenv("MR_PENGATE")) PEN_GATE = atof(e);
    if (const char* e = getenv("MR_PENHOLD")) PEN_HOLD = atof(e);
    if (const char* e = getenv("MR_PENEND")) PEN_END = atof(e);
    if (R > MAXR) { close(outFd); return 0; }   // outside the spec: keep the (valid) initial assignment
    st.init(orig);
    {
        // aggregate load bound; when it is ~0 the load can usually be removed completely and
        // the remaining objective is move costs, which the transient penalty would distort
        double lbAgg = 0;
        for (int r = 0; r < R; ++r) {
            ll su = 0, ss = 0;
            for (int p = 0; p < P; ++p) su += req[(size_t)p * R + r];
            for (int m = 0; m < M; ++m) ss += safeC[(size_t)m * R + r];
            if (su > ss) lbAgg += (double)loadW[r] * (double)(su - ss);
        }
        if (lbAgg < 1e-3 * (double)st.total()) PEN_L = 0;
        fprintf(stderr, "aggregate load bound %.0f -> penalty %.2f\n", lbAgg, PEN_L);
    }
    setLambda(PEN_L);
    bestAsg = orig; bestCost = st.total(); writtenCost = bestCost;
    ll initCost = bestCost;
    fprintf(stderr, "parsed %.2fs init cost %lld\n", elapsed(), initCost);

    shiftDescent(std::min(STOP_AT, elapsed() + 0.1 * (STOP_AT - elapsed())));
    fprintf(stderr, "after shift descent %.2fs cost %lld\n", elapsed(), st.total());
    // aggregate lower bound of load + balance cost (valid: total usage per
    // resource is fixed and both costs are convex sums of per-machine terms)
    double lbLoadBal = 0;
    {
        vector<double> tReq(R, 0), tSafe(R, 0), tCap(R, 0);
        for (int p = 0; p < P; ++p) for (int r = 0; r < R; ++r) tReq[r] += req[(size_t)p * R + r];
        for (int m = 0; m < M; ++m) for (int r = 0; r < R; ++r) { tSafe[r] += safeC[(size_t)m * R + r]; tCap[r] += cap[(size_t)m * R + r]; }
        for (int r = 0; r < R; ++r) if (tReq[r] > tSafe[r]) lbLoadBal += (double)loadW[r] * (tReq[r] - tSafe[r]);
        for (int b = 0; b < NB; ++b) {
            double v = (double)bT[b] * (tCap[bR1[b]] - tReq[bR1[b]]) - (tCap[bR2[b]] - tReq[bR2[b]]);
            if (v > 0) lbLoadBal += (double)bW[b] * v;
        }
    }
    double excessRatio = ((double)st.total() - lbLoadBal) / std::max(1.0, (double)st.total());
    fprintf(stderr, "aggregate bound %.0f, excess ratio after descent %.3g\n", lbLoadBal, excessRatio);
    saveBest(true);
    // ---- portfolio. Near-flat instances: LNS only. Otherwise (default,
    // probeFrac = 0): a race of short SA runs, the winner runs for saShare of
    // the rest, then LNS; then polish. The LNS probe and the SA-vs-LNS
    // comparison (saMargin) run only with the development knob MR_PROBE > 0. ----
    {
        double avail = STOP_AT - elapsed();
        double probeFrac = 0.0, raceFrac = 0.025, saShare = 0.7;
        if (const char* e = getenv("MR_PROBE")) probeFrac = atof(e);
        if (const char* e = getenv("MR_RACE")) raceFrac = atof(e);
        if (const char* e = getenv("MR_SASHARE")) saShare = atof(e);
        // near-flat instance: the descent already reached (almost) the aggregate
        // load+balance bound; what is left is mostly move cost, which the LNS
        // (return-home subproblems) removes better than the SA -> LNS only
        // 0.03: the flat public instances measure <= 0.0074 here at 300 s (b_9), the others
        // >= 0.105 (b_10), so the cut sits about 4x from both sides.
        double flatThr = 0.03;
        if (const char* e = getenv("MR_FLAT")) flatThr = atof(e);
        bool flat = excessRatio < flatThr;
        fprintf(stderr, "mode: %s\n", flat ? "flat -> LNS" : "SA first");
        {
            // Import-undo location repair (see lnsLoop) only where the aggregate load bound is positive:
            // there no machine may stay below safety, so a cross-location import can only be undone if
            // the importing location rebalances internally. Where the load can reach 0 (no machine above
            // safety), P0041's origin-side repair is kept alone.
            double loadLB = 0;
            for (int r = 0; r < R; ++r) {
                double su = 0, ss = 0;
                for (int p = 0; p < P; ++p) su += req[(size_t)p * R + r];
                for (int m = 0; m < M; ++m) ss += safeC[(size_t)m * R + r];
                if (su > ss) loadLB += (double)loadW[r] * (su - ss);
            }
            if (flat && loadLB > 0) IMPORT_UNDO = 0.5;
            fprintf(stderr, "import-undo share %.2f (aggregate load bound %.0f)\n", IMPORT_UNDO, loadLB);
        }
        if (flat && !getenv("MR_NOLOCAL")) {
            // Near-flat: the remaining cost will be move cost. Redo the descent from the initial
            // assignment, moves inside zero-move-cost groups (locations) first, so that fewer
            // processes cross locations. The regime decision above used the plain descent, so
            // the non-flat path is unchanged.
            if (bestIsCur) { bestAsg = st.asg; bestIsCur = false; }
            st.init(orig);
            bestIsCur = (st.total() == bestCost);
            shiftDescentLocal(std::min(STOP_AT, elapsed() + 0.05 * (STOP_AT - elapsed())));
            fprintf(stderr, "after local descent %.2fs cost %lld\n", elapsed(), st.total());
            shiftDescent(std::min(STOP_AT, elapsed() + 0.1 * (STOP_AT - elapsed())));
            fprintf(stderr, "after second shift descent %.2fs cost %lld\n", elapsed(), st.total());
            saveBest(true);
            avail = STOP_AT - elapsed();
        }
        if (!flat) {
        // 1. LNS probe from the descent state (no-op by default: probeFrac = 0)
        lnsLoop(std::min(STOP_AT, elapsed() + probeFrac * avail));
        saveBest(true);
        ll lnsProbe = bestCost;
        if (probeFrac > 0) fprintf(stderr, "lns probe %.2fs best %lld\n", elapsed(), lnsProbe);
        // 2. SA temperature scale from the initial state
        if (bestIsCur) { bestAsg = st.asg; bestIsCur = false; }
        st.init(orig);
        double Tunit = 1.0, Tp16 = 25.0;
        int noRace = 0;
        if (const char* e = getenv("MR_NORACE")) noRace = atoi(e);
        {
            vector<ll> pos;
            for (int it = 0; it < 200000 && pos.size() < 2000; ++it) {
                int p = rng.below(P), v = rng.below(M);
                ll d;
                if (shiftEval(p, v, &d) && d > 0) pos.push_back(d);
            }
            if (!pos.empty()) {
                std::sort(pos.begin(), pos.end());
                Tunit = std::max(1.0, (double)pos[pos.size() / 10]);
                Tp16 = 25.0 * std::max(1.0, (double)pos[pos.size() / 2]);
            }
        }
        fprintf(stderr, "Tunit %.3g  T(P0016 rule) %.3g\n", Tunit, Tp16);
        // 3. race: complete short SA runs from the initial state over two move-
        // selection styles (0: P0016's focused selection, 1: uniform selection
        // as in P0020) and several start temperatures (multiples of Tunit; for
        // style 0 also P0016's own rule). A style's list grows by x10 while its
        // hottest run wins overall (up to 1e5).
        struct Cand { int style; double mul; };
        vector<Cand> cands = {{0, 1000.0}, {0, Tp16 / Tunit}, {0, 10000.0}, {1, 100.0}, {1, 1000.0}, {1, 10000.0}};
        double winMul = Tp16 / Tunit;
        int winStyle = 0;
        ll raceBest = -1;
        double sliceLen = raceFrac * avail;
        if (noRace) { cands.clear(); raceBest = 0; }
        auto setStyle = [](int style) {
            if (style == 0) { SA_FOCUS = 0.9; SA_SWAP = 0.3; SA_HOMEP = 0.3; SA_NEAR = 0.7; }
            else { SA_FOCUS = 0.0; SA_SWAP = 0.5; SA_HOMEP = 0.2; SA_NEAR = 0.0; }
        };
        for (size_t ci = 0; ci < cands.size(); ++ci) {
            Cand c = cands[ci];
            if (elapsed() + sliceLen > STOP_AT) break;
            // keep a new best of the previous slice before resetting the state
            if (bestIsCur) { bestAsg = st.asg; bestIsCur = false; }
            st.init(orig);
            setStyle(c.style);
            ll b = saRun(Tunit * c.mul, elapsed() + sliceLen, 1e-5);
            fprintf(stderr, "  race style=%d mul=%g best=%lld t=%.1f\n", c.style, c.mul, b, elapsed());
            if (raceBest < 0 || b < raceBest) { raceBest = b; winMul = c.mul; winStyle = c.style; }
            // the hottest run of this style is the overall winner: try hotter
            bool hottestOfStyle = true;
            for (size_t j = 0; j < cands.size(); ++j) if (cands[j].style == c.style && cands[j].mul > c.mul) hottestOfStyle = false;
            if (hottestOfStyle && winMul == c.mul && winStyle == c.style && c.mul < 1e5) cands.push_back({c.style, c.mul * 10.0});
        }
        setStyle(winStyle);
        saveBest(true);
        if (bestIsCur) { bestAsg = st.asg; bestIsCur = false; }
        // only with MR_PROBE > 0: SA must win clearly (1 % of the cost) over the
        // LNS probe; by default there is no probe and SA always runs first
        double saMargin = 0.01;
        if (const char* e = getenv("MR_SAMARGIN")) saMargin = atof(e);
        bool saWins = raceBest >= 0 && (double)raceBest < (double)lnsProbe * (1.0 - saMargin);
        if (probeFrac <= 0) saWins = true;   // default: no probe, SA always runs first
        if (const char* e = getenv("MR_FORCE")) saWins = atoi(e) == 1;
        if (probeFrac > 0)
            fprintf(stderr, "decision: %s (sa race %lld, lns probe %lld, style %d mul %g) t=%.1f\n",
                    saWins ? "SA" : "LNS", raceBest, lnsProbe, winStyle, winMul, elapsed());
        else
            fprintf(stderr, "race winner: style %d mul %g best %lld (no probe) t=%.1f\n",
                    winStyle, winMul, raceBest, elapsed());
        st.init(bestAsg);
        bestIsCur = (st.total() == bestCost);
        if (saWins) {
            double rest = STOP_AT - elapsed();
            saRun(Tunit * winMul, elapsed() + saShare * rest, 1e-5);
            saveBest(true);
            if (bestIsCur) { bestAsg = st.asg; bestIsCur = false; }
            st.init(bestAsg);
            bestIsCur = (st.total() == bestCost);
        }
        }   // !flat
        double polishFrac = 0.04;
        if (const char* e = getenv("MR_POLISH")) polishFrac = atof(e);
        double polishAt = STOP_AT - polishFrac * (STOP_AT - elapsed());
        lnsLoop(polishAt);
        saveBest(true);
        if (polishFrac > 0) {
            if (bestIsCur) { bestAsg = st.asg; bestIsCur = false; }
            st.init(bestAsg);
            bestIsCur = (st.total() == bestCost);
            // polish; if it converges early, alternate short LNS runs and polish
            while (true) {
                polish(STOP_AT);
                double left = STOP_AT - elapsed();
                if (left < 0.3) break;
                lnsLoop(elapsed() + 0.5 * left);
                saveBest(true);
                if (bestIsCur) { bestAsg = st.asg; bestIsCur = false; }
                st.init(bestAsg);
                bestIsCur = (st.total() == bestCost);
            }
        }
        fprintf(stderr, "consol impr %lld gain %.0f work %.0f\n", consolImpr, consolGain, consolWork);
        fprintf(stderr, "lns iters %lld improving %lld cut %lld nodes %lld; sa iters %lld acc %lld\n",
                lnsIters, lnsImpr, lnsCut, lnsNodes, saIters, saAccepted);
    }
    saveBest(true);
    fprintf(stderr, "final %.2fs cost %lld (init %lld)\n", elapsed(), bestCost, initCost);
    {
        st.init(bestAsg);
        ll ld = 0, bl = 0;
        for (int m = 0; m < M; ++m) {
            const ll* u = &st.used[(size_t)m * R];
            for (int r = 0; r < R; ++r) { ll o = u[r] - safeC[(size_t)m * R + r]; if (o > 0) ld += loadW[r] * o; }
        }
        bl = st.sumMach - ld;
        fprintf(stderr, "breakdown load %lld bal %lld pmc %lld smc %lld mmc %lld\n", ld, bl, wPMC * st.sumPmc, wSMC * st.maxMoved, wMMC * st.sumMmc);
    }
    close(outFd);
    return 0;
}
