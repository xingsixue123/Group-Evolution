// CB-CTT (ITC2007 track 3) solver: greedy construction + simulated annealing.
// Reads a .ctt instance on stdin, writes "<Course> <Room> <Day> <Period>" lines on stdout.
// Time budget from env CTT_TIME_LIMIT (seconds, default 240).
// Debug: ctt --eval instance.ctt solution.sol   prints the cost breakdown.
#include <bits/stdc++.h>
using namespace std;

static chrono::steady_clock::time_point T_START;
static bool CHECK_DELTA = false, TRACE = false, gaveUp = false;
static bool USE_CPU_CLOCK = false;   // experiments only (CTT_CPUCLOCK=1): budget by process CPU time
static double elapsed() {
    if (USE_CPU_CLOCK) { timespec ts; clock_gettime(CLOCK_PROCESS_CPUTIME_ID, &ts); return ts.tv_sec + ts.tv_nsec * 1e-9; }
    return chrono::duration<double>(chrono::steady_clock::now() - T_START).count();
}

struct Rng {
    uint64_t s;
    explicit Rng(uint64_t seed) : s(seed ? seed : 88172645463325252ULL) {}
    uint64_t next() { // splitmix64
        uint64_t z = (s += 0x9E3779B97F4A7C15ULL);
        z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL;
        z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL;
        return z ^ (z >> 31);
    }
    int below(int n) { return (int)(((next() >> 32) * (uint64_t)n) >> 32); }
    double uni() { return (next() >> 11) * (1.0 / 9007199254740992.0); }
};

// ---------------------------------------------------------------- instance
struct Instance {
    string name;
    int C = 0, R = 0, D = 0, PPD = 0, Q = 0, T = 0, K = 0, L = 0;
    vector<string> cname, rname;
    vector<int> teacher, nlect, mwd, stud, cap;
    vector<vector<int>> currOf;   // curricula of each course
    vector<vector<int>> members;  // courses of each curriculum
    vector<char> avail;           // C*T
    vector<int> capPen;           // C*R
    vector<int> lectCourse;       // L
    vector<vector<int>> nbr;      // conflicting courses (shared teacher or curriculum)
    vector<int> navail;
    vector<char> conf;            // C*C conflict matrix (incl. same course)
    vector<int> firstLect;        // lectures of course c are firstLect[c] .. firstLect[c]+nlect[c]-1
    vector<int> roomOrder;        // C*R: rooms of each course by increasing capacity penalty
};

static bool readInstance(istream& in, Instance& I) {
    string tok;
    unordered_map<string, int> cidx, tidx;
    int nc = -1, nr = -1, nq = -1, nu = -1;
    while (in >> tok) {
        if (tok == "Name:") in >> I.name;
        else if (tok == "Courses:") in >> nc;
        else if (tok == "Rooms:") in >> nr;
        else if (tok == "Days:") in >> I.D;
        else if (tok == "Periods_per_day:") in >> I.PPD;
        else if (tok == "Curricula:") in >> nq;
        else if (tok == "Constraints:") in >> nu;
        else if (tok == "COURSES:") {
            for (int i = 0; i < nc; i++) {
                string c, t; int nl, md, st;
                in >> c >> t >> nl >> md >> st;
                cidx[c] = i;
                I.cname.push_back(c);
                auto it = tidx.find(t);
                int tid;
                if (it == tidx.end()) { tid = (int)tidx.size(); tidx[t] = tid; } else tid = it->second;
                I.teacher.push_back(tid);
                I.nlect.push_back(nl); I.mwd.push_back(md); I.stud.push_back(st);
            }
        } else if (tok == "ROOMS:") {
            for (int i = 0; i < nr; i++) {
                string r; int c; in >> r >> c;
                I.rname.push_back(r); I.cap.push_back(c);
            }
        } else if (tok == "CURRICULA:") {
            I.currOf.assign(nc, {});
            for (int i = 0; i < nq; i++) {
                string q; int m; in >> q >> m;
                vector<int> mem;
                for (int j = 0; j < m; j++) {
                    string c; in >> c;
                    auto it = cidx.find(c);
                    if (it != cidx.end() && find(mem.begin(), mem.end(), it->second) == mem.end())
                        mem.push_back(it->second);
                }
                for (int c : mem) I.currOf[c].push_back(i);
                I.members.push_back(mem);
            }
        } else if (tok == "UNAVAILABILITY_CONSTRAINTS:") {
            I.C = nc; I.R = nr; I.Q = nq; I.T = I.D * I.PPD;
            I.avail.assign((size_t)I.C * I.T, 1);
            for (int i = 0; i < nu; i++) {
                string c; int d, p; in >> c >> d >> p;
                auto it = cidx.find(c);
                if (it != cidx.end() && d >= 0 && d < I.D && p >= 0 && p < I.PPD)
                    I.avail[(size_t)it->second * I.T + d * I.PPD + p] = 0;
            }
        } else if (tok == "END.") break;
    }
    if (nc <= 0 || nr <= 0 || I.D <= 0 || I.PPD <= 0) return false;
    I.C = nc; I.R = nr; I.Q = max(nq, 0); I.T = I.D * I.PPD;
    if ((int)I.currOf.size() != I.C) I.currOf.assign(I.C, {});
    if ((int)I.avail.size() != I.C * I.T) I.avail.assign((size_t)I.C * I.T, 1);
    I.K = (int)tidx.size();
    I.capPen.assign((size_t)I.C * I.R, 0);
    for (int c = 0; c < I.C; c++)
        for (int r = 0; r < I.R; r++) I.capPen[c * I.R + r] = max(0, I.stud[c] - I.cap[r]);
    for (int c = 0; c < I.C; c++) {
        I.firstLect.push_back((int)I.lectCourse.size());
        for (int k = 0; k < I.nlect[c]; k++) I.lectCourse.push_back(c);
    }
    I.L = (int)I.lectCourse.size();
    I.nbr.assign(I.C, {});
    for (int a = 0; a < I.C; a++)
        for (int b = 0; b < I.C; b++) {
            if (a == b) continue;
            bool conf = I.teacher[a] == I.teacher[b];
            if (!conf)
                for (int q : I.currOf[a])
                    if (find(I.currOf[b].begin(), I.currOf[b].end(), q) != I.currOf[b].end()) { conf = true; break; }
            if (conf) I.nbr[a].push_back(b);
        }
    I.conf.assign((size_t)I.C * I.C, 0);
    for (int a = 0; a < I.C; a++) {
        I.conf[(size_t)a * I.C + a] = 1;
        for (int b : I.nbr[a]) I.conf[(size_t)a * I.C + b] = 1;
    }
    I.roomOrder.resize((size_t)I.C * I.R);
    for (int c = 0; c < I.C; c++) {
        int* o = &I.roomOrder[(size_t)c * I.R];
        for (int r = 0; r < I.R; r++) o[r] = r;
        stable_sort(o, o + I.R, [&](int x, int y) { return I.capPen[c * I.R + x] < I.capPen[c * I.R + y]; });
    }
    I.navail.assign(I.C, 0);
    for (int c = 0; c < I.C; c++)
        for (int t = 0; t < I.T; t++) I.navail[c] += I.avail[c * I.T + t];
    return true;
}

// ---------------------------------------------------------------- state
struct State {
    const Instance* I;
    int T, R, D, PPD;
    vector<int> lt, lr;       // lecture -> period, room
    vector<int> roomAt;       // T*R -> lecture or -1
    vector<int> cc;           // Q*T curriculum-period counts
    vector<int> tc;           // K*T teacher-period counts
    vector<int> cdc;          // C*D course-day counts
    vector<int> wd;           // C working days
    vector<int> crc;          // C*R course-room counts
    vector<int> nr;           // C distinct rooms
    long conflicts = 0;       // sum over groups of n(n-1)/2
    long unav = 0;            // lectures in unavailable periods
    inline long hard() const { return conflicts + unav; }
    long soft = 0;

    void init(const Instance& in) {
        I = &in; T = in.T; R = in.R; D = in.D; PPD = in.PPD;
        lt.assign(in.L, -1); lr.assign(in.L, -1);
        roomAt.assign((size_t)T * R, -1);
        cc.assign((size_t)in.Q * T, 0);
        tc.assign((size_t)in.K * T, 0);
        cdc.assign((size_t)in.C * D, 0);
        wd.assign(in.C, 0);
        crc.assign((size_t)in.C * R, 0);
        nr.assign(in.C, 0);
        conflicts = 0; unav = 0; soft = 0;
        for (int c = 0; c < in.C; c++) soft += mwdPen(c);
    }
    inline int iso(int q, int t) const {
        const int* row = &cc[(size_t)q * T];
        int n = row[t];
        if (!n) return 0;
        int p = t % PPD;
        if (p > 0 && row[t - 1]) return 0;
        if (p < PPD - 1 && row[t + 1]) return 0;
        return n;
    }
    inline int isoWin(int q, int t) const {
        int p = t % PPD, s = iso(q, t);
        if (p > 0) s += iso(q, t - 1);
        if (p < PPD - 1) s += iso(q, t + 1);
        return s;
    }
    inline int mwdPen(int c) const { int d = I->mwd[c] - wd[c]; return d > 0 ? 5 * d : 0; }
    inline int stabPen(int c) const { return nr[c] > 1 ? nr[c] - 1 : 0; }

    // remove lecture l from (lt[l], lr[l]); updates costs
    void remove(int l) {
        const Instance& in = *I;
        int c = in.lectCourse[l], t = lt[l], r = lr[l];
        roomAt[t * R + r] = -1;
        if (!in.avail[c * T + t]) unav--;
        soft -= in.capPen[c * R + r];
        if (--crc[c * R + r] == 0) { soft -= stabPen(c); nr[c]--; soft += stabPen(c); }
        int d = t / PPD;
        if (--cdc[c * D + d] == 0) { soft -= mwdPen(c); wd[c]--; soft += mwdPen(c); }
        int& tcount = tc[in.teacher[c] * T + t];
        tcount--; conflicts -= tcount;
        for (int q : in.currOf[c]) {
            int* row = &cc[(size_t)q * T];
            soft += 2 * isoDecDelta(row, t);
            row[t]--; conflicts -= row[t];
        }
        lt[l] = -1; lr[l] = -1;
    }
    void insert(int l, int t, int r) {
        const Instance& in = *I;
        int c = in.lectCourse[l];
        roomAt[t * R + r] = l;
        if (!in.avail[c * T + t]) unav++;
        lt[l] = t; lr[l] = r;
        soft += in.capPen[c * R + r];
        if (crc[c * R + r]++ == 0) { soft -= stabPen(c); nr[c]++; soft += stabPen(c); }
        int d = t / PPD;
        if (cdc[c * D + d]++ == 0) { soft -= mwdPen(c); wd[c]++; soft += mwdPen(c); }
        int& tcount = tc[in.teacher[c] * T + t];
        conflicts += tcount; tcount++;
        for (int q : in.currOf[c]) {
            int* row = &cc[(size_t)q * T];
            soft += 2 * isoIncDelta(row, t);
            conflicts += row[t]; row[t]++;
        }
    }
    // Delta of moving lecture a (course ca, at t1,r1) to (t2,r2) while lecture b
    // (or -1) at (t2,r2) moves to (t1,r1). Requires b's course != ca. State unchanged.
    void deltaMove(int a, int t2, int r2, int b, long& dConf, long& dSoft) {
        const Instance& in = *I;
        int ca = in.lectCourse[a], t1 = lt[a], r1 = lr[a];
        int cb = b >= 0 ? in.lectCourse[b] : -1;
        long dc = 0, ds = 0;
        if (r1 != r2) {
            ds += in.capPen[ca * R + r2] - in.capPen[ca * R + r1];
            int n = nr[ca] - (crc[ca * R + r1] == 1) + (crc[ca * R + r2] == 0);
            ds += (n > 1 ? n - 1 : 0) - stabPen(ca);
            if (cb >= 0) {
                ds += in.capPen[cb * R + r1] - in.capPen[cb * R + r2];
                int m = nr[cb] - (crc[cb * R + r2] == 1) + (crc[cb * R + r1] == 0);
                ds += (m > 1 ? m - 1 : 0) - stabPen(cb);
            }
        }
        if (t1 != t2) {
            int d1 = t1 / PPD, d2 = t2 / PPD;
            if (d1 != d2) {
                int w = wd[ca] - (cdc[ca * D + d1] == 1) + (cdc[ca * D + d2] == 0);
                int e = in.mwd[ca] - w;
                ds += (e > 0 ? 5 * e : 0) - mwdPen(ca);
                if (cb >= 0) {
                    int v = wd[cb] - (cdc[cb * D + d2] == 1) + (cdc[cb * D + d1] == 0);
                    int f = in.mwd[cb] - v;
                    ds += (f > 0 ? 5 * f : 0) - mwdPen(cb);
                }
            }
            int ka = in.teacher[ca], kb = cb >= 0 ? in.teacher[cb] : -1;
            if (ka != kb) {
                dc += -(tc[ka * T + t1] - 1) + tc[ka * T + t2];
                if (kb >= 0) dc += -(tc[kb * T + t2] - 1) + tc[kb * T + t1];
            }
            for (int q : in.currOf[ca]) {
                if (cb >= 0 && inCurr(cb, q)) continue;
                int* row = &cc[(size_t)q * T];
                dc += -(row[t1] - 1) + row[t2];
                ds += 2 * isoShift(row, t1, t2);
            }
            if (cb >= 0)
                for (int q : in.currOf[cb]) {
                    if (inCurr(ca, q)) continue;
                    int* row = &cc[(size_t)q * T];
                    dc += -(row[t2] - 1) + row[t1];
                    ds += 2 * isoShift(row, t2, t1);
                }
        }
        if (t1 != t2) {
            const char* av = in.avail.data();
            dc += !av[ca * T + t2] - !av[ca * T + t1];
            if (cb >= 0) dc += !av[cb * T + t1] - !av[cb * T + t2];
        }
        dConf = dc; dSoft = ds;
    }
    // change of the isolated-lecture count of a curriculum row when row[t] increases by one
    inline int isoIncDelta(const int* row, int t) const {
        int p = t % PPD, n = row[t];
        int L = p > 0 ? row[t - 1] : 0, Rr = p < PPD - 1 ? row[t + 1] : 0;
        int d = 0;
        if (L == 0 && Rr == 0) d += 1;                  // t isolated: n -> n+1 (n==0 too)
        else if (n == 0) {
            // t not isolated after; neighbours that were isolated stop being isolated
            if (L > 0 && (p - 1 == 0 || row[t - 2] == 0)) d -= L;
            if (Rr > 0 && (p + 1 == PPD - 1 || row[t + 2] == 0)) d -= Rr;
        }
        return d;
    }
    // change of the isolated-lecture count when row[t] (>= 1) decreases by one
    inline int isoDecDelta(const int* row, int t) const {
        int p = t % PPD, n = row[t];
        int L = p > 0 ? row[t - 1] : 0, Rr = p < PPD - 1 ? row[t + 1] : 0;
        int d = 0;
        if (L == 0 && Rr == 0) d -= 1;
        else if (n == 1) {
            if (L > 0 && (p - 1 == 0 || row[t - 2] == 0)) d += L;
            if (Rr > 0 && (p + 1 == PPD - 1 || row[t + 2] == 0)) d += Rr;
        }
        return d;
    }
    inline bool inCurr(int c, int q) const {
        for (int x : I->currOf[c]) if (x == q) return true;
        return false;
    }
    inline int isoRow(const int* row, int t) const {
        int n = row[t];
        if (!n) return 0;
        int p = t % PPD;
        if (p > 0 && row[t - 1]) return 0;
        if (p < PPD - 1 && row[t + 1]) return 0;
        return n;
    }
    // isolation change in a curriculum row when one lecture moves from period x to y
    int isoShift(int* row, int x, int y) const {
        if (x / PPD != y / PPD || x - y >= 3 || y - x >= 3) return isoDecDelta(row, x) + isoIncDelta(row, y);
        int ps[6], np = 0;
        auto add = [&](int t) {
            for (int i = 0; i < np; i++) if (ps[i] == t) return;
            ps[np++] = t;
        };
        int px = x % PPD, py = y % PPD;
        add(x); if (px > 0) add(x - 1); if (px < PPD - 1) add(x + 1);
        add(y); if (py > 0) add(y - 1); if (py < PPD - 1) add(y + 1);
        int before = 0, after = 0;
        for (int i = 0; i < np; i++) before += isoRow(row, ps[i]);
        row[x]--; row[y]++;
        for (int i = 0; i < np; i++) after += isoRow(row, ps[i]);
        row[x]++; row[y]--;
        return after - before;
    }
    // full recomputation of costs (validator semantics for soft); returns soft
    long fullSoft(long* capOut = nullptr, long* mwdOut = nullptr, long* ccOut = nullptr, long* stOut = nullptr) const {
        const Instance& in = *I;
        long cap = 0, mw = 0, cp = 0, st = 0;
        vector<int> ccx((size_t)in.Q * T, 0), cd((size_t)in.C * D, 0);
        vector<set<int>> rooms(in.C);
        for (int l = 0; l < in.L; l++) {
            int c = in.lectCourse[l];
            if (lt[l] < 0) continue;
            cap += in.capPen[c * R + lr[l]];
            cd[c * D + lt[l] / PPD]++;
            rooms[c].insert(lr[l]);
            for (int q : in.currOf[c]) ccx[(size_t)q * T + lt[l]]++;
        }
        for (int c = 0; c < in.C; c++) {
            int w = 0;
            for (int d = 0; d < D; d++) w += cd[c * D + d] > 0;
            if (w < in.mwd[c]) mw += in.mwd[c] - w;
            if (rooms[c].size() > 1) st += rooms[c].size() - 1;
        }
        for (int q = 0; q < in.Q; q++)
            for (int t = 0; t < T; t++) {
                int n = ccx[(size_t)q * T + t];
                if (!n) continue;
                int p = t % PPD;
                bool adj = (p > 0 && ccx[(size_t)q * T + t - 1]) || (p < PPD - 1 && ccx[(size_t)q * T + t + 1]);
                if (!adj) cp += n;
            }
        if (capOut) { *capOut = cap; *mwdOut = 5 * mw; *ccOut = 2 * cp; *stOut = st; }
        return cap + 5 * mw + 2 * cp + st;
    }
};

// ---------------------------------------------------------------- construction
// Greedy: place lectures of the most constrained courses first, each at the
// feasible (period, room) with the fewest new conflicts, then least soft cost.
static void construct(const Instance& in, State& S, Rng& rng) {
    vector<int> order(in.L);
    iota(order.begin(), order.end(), 0);
    vector<double> key(in.C);
    for (int c = 0; c < in.C; c++)
        key[c] = (double)in.navail[c] / max(1, in.nlect[c]) - 0.5 * in.nbr[c].size() / 10.0 + rng.uni() * 0.01;
    stable_sort(order.begin(), order.end(), [&](int a, int b) {
        return key[in.lectCourse[a]] < key[in.lectCourse[b]];
    });
    for (int l : order) {
        int c = in.lectCourse[l];
        long bestScore = LONG_MAX; int bt = -1, br = -1, ties = 0;
        for (int t = 0; t < in.T; t++) {
            if (!in.avail[c * in.T + t]) continue;
            for (int r = 0; r < in.R; r++) {
                if (S.roomAt[t * in.R + r] >= 0) continue;
                long c0 = S.hard(), s0 = S.soft;
                S.insert(l, t, r);
                long score = (S.hard() - c0) * 1000 + (S.soft - s0);
                S.remove(l);
                if (score < bestScore) { bestScore = score; bt = t; br = r; ties = 1; }
                else if (score == bestScore && rng.below(++ties) == 0) { bt = t; br = r; }
            }
        }
        if (bt < 0) {
            // no free available slot: take any free slot (availability broken; repaired later)
            for (int t = 0; t < in.T && bt < 0; t++)
                for (int r = 0; r < in.R; r++)
                    if (S.roomAt[t * in.R + r] < 0 && in.avail[c * in.T + t]) { bt = t; br = r; break; }
            for (int t = 0; t < in.T && bt < 0; t++)
                for (int r = 0; r < in.R; r++)
                    if (S.roomAt[t * in.R + r] < 0) { bt = t; br = r; break; }
        }
        S.insert(l, bt, br);
    }
}

// Conflict-free construction (IFS style, from my P0009 line): repeatedly take the pending lecture with the
// fewest hard-feasible periods; place it at its cheapest feasible (period, room); if it has none, put it in
// the available period with the fewest conflicting lectures (short tabu against re-ejection), unassigning
// those lectures (and one occupant if the period is full). Returns true iff every lecture is placed with
// zero hard violations before the deadline; otherwise S is left partial (caller re-initialises).
static bool constructIFS(const Instance& in, State& S, Rng& rng, double deadline) {
    const int T = in.T, R = in.R;
    auto canPlace = [&](int c, int t) {
        if (!in.avail[c * T + t] || S.tc[in.teacher[c] * T + t]) return false;
        for (int q : in.currOf[c]) if (S.cc[(size_t)q * T + t]) return false;
        return true;
    };
    vector<int> nInT(T, 0), tabu((size_t)in.L * T, 0), pending(in.L);
    iota(pending.begin(), pending.end(), 0);
    for (int l = 0; l < in.L; l++) if (S.lt[l] >= 0) S.remove(l);
    long it = 0;
    while (!pending.empty()) {
        if ((it & 63) == 0 && elapsed() > deadline) return false;
        it++;
        int bi = -1, bestCnt = INT_MAX; double bestKey = 1e18;
        for (int i = 0; i < (int)pending.size(); i++) {
            int c = in.lectCourse[pending[i]], cnt = 0;
            for (int t = 0; t < T; t++) if (nInT[t] < R && canPlace(c, t)) cnt++;
            double key = (double)in.navail[c] / max(1, in.nlect[c]) + rng.uni() * 0.01;
            if (cnt < bestCnt || (cnt == bestCnt && key < bestKey)) { bestCnt = cnt; bestKey = key; bi = i; }
        }
        int l = pending[bi], c = in.lectCourse[l];
        pending[bi] = pending.back(); pending.pop_back();
        if (bestCnt > 0) {
            long best = LONG_MAX; int bt = -1, br = -1, ties = 0;
            for (int t = 0; t < T; t++) {
                if (nInT[t] >= R || !canPlace(c, t)) continue;
                for (int r = 0; r < R; r++) {
                    if (S.roomAt[t * R + r] >= 0) continue;
                    long s0 = S.soft;
                    S.insert(l, t, r);
                    long v = S.soft - s0;
                    S.remove(l);
                    if (v < best) { best = v; bt = t; br = r; ties = 1; }
                    else if (v == best && rng.below(++ties) == 0) { bt = t; br = r; }
                }
            }
            S.insert(l, bt, br); nInT[bt]++;
            continue;
        }
        int bt = -1; double bs = 1e18;
        for (int t = 0; t < T; t++) {
            if (!in.avail[c * T + t]) continue;
            int n = 0, freeRoom = 0;
            for (int r = 0; r < R; r++) {
                int l2 = S.roomAt[t * R + r];
                if (l2 < 0) freeRoom = 1;
                else if (in.conf[(size_t)c * in.C + in.lectCourse[l2]]) n++;
            }
            if (!freeRoom && n == 0) n = 1;
            double sc = n + (tabu[(size_t)l * T + t] > it ? 1000 : 0) + rng.uni() * 0.5;
            if (sc < bs) { bs = sc; bt = t; }
        }
        if (bt < 0) return false;   // course without any available period
        for (int r = 0; r < R; r++) {
            int l2 = S.roomAt[bt * R + r];
            if (l2 >= 0 && in.conf[(size_t)c * in.C + in.lectCourse[l2]]) {
                S.remove(l2); nInT[bt]--; pending.push_back(l2); tabu[(size_t)l2 * T + bt] = (int)it + 10 + rng.below(10);
            }
        }
        if (nInT[bt] >= R) {
            int r = rng.below(R), l2 = S.roomAt[bt * R + r];
            S.remove(l2); nInT[bt]--; pending.push_back(l2); tabu[(size_t)l2 * T + bt] = (int)it + 10 + rng.below(10);
        }
        int br = -1, bv = INT_MAX;
        for (int r = 0; r < R; r++)
            if (S.roomAt[bt * R + r] < 0) {
                int v = in.capPen[c * R + r] + (S.crc[c * R + r] == 0 && S.nr[c] > 0 ? 1 : 0);
                if (v < bv) { bv = v; br = r; }
            }
        S.insert(l, bt, br); nInT[bt]++;
    }
    return S.hard() == 0;
}

// Feasibility-first construction: IFS for up to `ifsSecs` (attempts with growing caps), else the penalty-based
// greedy construction above (the annealing then repairs conflicts).
static bool buildStart(const Instance& in, State& S, Rng& rng, double ifsSecs) {
    double end = elapsed() + ifsSecs;
    for (int a = 0; elapsed() < end; a++) {
        S.init(in);
        if (constructIFS(in, S, rng, min(end, elapsed() + 1.0 * (a + 1)))) return true;
    }
    S.init(in);
    construct(in, S, rng);
    return S.hard() == 0;
}

static bool availOk(const Instance& in, const State& S) {
    for (int l = 0; l < in.L; l++)
        if (!in.avail[in.lectCourse[l] * in.T + S.lt[l]]) return false;
    return true;
}

// ---------------------------------------------------------------- annealing
struct Params {
    double t0 = 8.0, tend = 0.05;
    int hardW = 5;
    double pKeepRoom = 0.5;   // in period move, keep the current room
    double pRoomMove = 0.15;  // pure room move
    double pKempe = 0.3;      // Kempe chain move between two periods
    double pLns = 0.03;       // small destroy/repair move
    double pCourseRoom = 0.0; // course-room move
    double pLnsEnd = -1;      // if >= 0: LNS rate ramps linearly from pLns to pLnsEnd over the run
    double giveUpAt = 0;      // >0: stop (gaveUp) if still no feasible timetable at this time
    double lnsTmul = 1.0;     // LNS moves are accepted at temperature lnsTmul * T
    int lnsModes = 15;        // bit mask: 1 course, 2 curriculum-day, 4 conflict-day, 8 curriculum two days
    long maxIters = 0;        // >0: schedule by iteration count (experiments only)
    double wEps = 0.002;      // hard-weight adaptation rate per 1024 iterations
};

// Kempe chain between periods t1 (holding lecture a) and t2: every lecture in
// the chain changes period; lectures keep their room when free, otherwise take
// the free room with the lowest capacity/stability penalty. Returns false
// (state unchanged) when the chain cannot be applied.
struct Kempe {
    vector<int> A, B, moved, oldT, oldR;
    vector<char> inChain;
    bool apply(const Instance& in, State& S, int a, int t2) {
        const int R = in.R, T = in.T;
        int t1 = S.lt[a];
        if ((int)inChain.size() != in.L) inChain.assign(in.L, 0);
        A.clear(); B.clear();
        A.push_back(a); inChain[a] = 1;
        size_t ia = 0, ib = 0;
        bool ok = true;
        while (ok && (ia < A.size() || ib < B.size())) {
            if (ia < A.size()) {
                int ca = in.lectCourse[A[ia++]];
                if (!in.avail[ca * T + t2]) { ok = false; break; }
                for (int r = 0; r < R; r++) {
                    int y = S.roomAt[t2 * R + r];
                    if (y >= 0 && !inChain[y] && in.conf[(size_t)ca * in.C + in.lectCourse[y]]) { inChain[y] = 1; B.push_back(y); }
                }
            } else {
                int cb = in.lectCourse[B[ib++]];
                if (!in.avail[cb * T + t1]) { ok = false; break; }
                for (int r = 0; r < R; r++) {
                    int x = S.roomAt[t1 * R + r];
                    if (x >= 0 && !inChain[x] && in.conf[(size_t)cb * in.C + in.lectCourse[x]]) { inChain[x] = 1; A.push_back(x); }
                }
            }
        }
        if (ok) {
            int n1 = 0, n2 = 0;
            for (int r = 0; r < R; r++) { n1 += S.roomAt[t1 * R + r] >= 0; n2 += S.roomAt[t2 * R + r] >= 0; }
            if (n2 - (int)B.size() + (int)A.size() > R || n1 - (int)A.size() + (int)B.size() > R) ok = false;
        }
        if (!ok) {
            for (int x : A) inChain[x] = 0;
            for (int y : B) inChain[y] = 0;
            return false;
        }
        moved.clear(); oldT.clear(); oldR.clear();
        for (int x : A) { moved.push_back(x); oldT.push_back(t1); oldR.push_back(S.lr[x]); }
        for (int y : B) { moved.push_back(y); oldT.push_back(t2); oldR.push_back(S.lr[y]); }
        for (int x : moved) { S.remove(x); inChain[x] = 0; }
        for (size_t i = 0; i < moved.size(); i++) {
            int x = moved[i], c = in.lectCourse[x];
            int nt = oldT[i] == t1 ? t2 : t1;
            int r0 = oldR[i];
            int br = -1;
            if (S.roomAt[nt * R + r0] < 0) br = r0;
            else {
                int bs = INT_MAX;
                for (int r = 0; r < R; r++) {
                    if (S.roomAt[nt * R + r] >= 0) continue;
                    int sc = in.capPen[c * R + r] + (S.crc[c * R + r] ? 0 : 1);
                    if (sc < bs) { bs = sc; br = r; }
                }
            }
            S.insert(x, nt, br);
        }
        return true;
    }
    void undo(State& S) {
        for (int x : moved) S.remove(x);
        for (size_t i = 0; i < moved.size(); i++) S.insert(moved[i], oldT[i], oldR[i]);
    }
};


// Small large-neighbourhood move: remove a related set of lectures (all of a
// course, or all of a curriculum on one day, or a random lecture plus lectures
// of conflicting courses on the same day), then reinsert them one by one in
// random order, each at the (period, room) of least weighted cost.
struct Lns {
    vector<int> rem, oldT, oldR;
    // cost of inserting lecture l (currently unassigned) at period t, room part excluded
    static double periodPart(const Instance& in, State& S, int l, int t, double W) {
        int c = in.lectCourse[l], T = in.T, PPD = in.PPD;
        long conf = S.tc[in.teacher[c] * T + t];
        long ds = 0;
        if (S.cdc[c * in.D + t / PPD] == 0 && S.wd[c] < in.mwd[c]) ds -= 5;
        for (int q : in.currOf[c]) {
            const int* row = &S.cc[(size_t)q * T];
            conf += row[t];
            ds += 2 * S.isoIncDelta(row, t);
        }
        return W * conf + ds;
    }
    bool apply(const Instance& in, State& S, Rng& rng, double W, int mode) {
        const int T = in.T, R = in.R, PPD = in.PPD;
        rem.clear();
        int a = rng.below(in.L);
        int ca = in.lectCourse[a];
        if (mode == 0) {
            for (int k = 0; k < in.nlect[ca]; k++) rem.push_back(in.firstLect[ca] + k);
        } else if (mode == 1) {
            if (in.currOf[ca].empty()) return false;
            int q = in.currOf[ca][rng.below((int)in.currOf[ca].size())];
            int d = S.lt[a] / PPD;
            for (int c : in.members[q])
                for (int k = 0; k < in.nlect[c]; k++) {
                    int l = in.firstLect[c] + k;
                    if (S.lt[l] / PPD == d) rem.push_back(l);
                }
        } else if (mode == 3) {
            if (in.currOf[ca].empty() || in.D < 2) return false;
            int q = in.currOf[ca][rng.below((int)in.currOf[ca].size())];
            int d = S.lt[a] / PPD, d2 = rng.below(in.D - 1);
            if (d2 >= d) d2++;
            for (int c : in.members[q])
                for (int k = 0; k < in.nlect[c]; k++) {
                    int l = in.firstLect[c] + k, dl = S.lt[l] / PPD;
                    if (dl == d || dl == d2) rem.push_back(l);
                }
        } else {
            int d = S.lt[a] / PPD;
            rem.push_back(a);
            for (int c : in.nbr[ca])
                for (int k = 0; k < in.nlect[c]; k++) {
                    int l = in.firstLect[c] + k;
                    if (S.lt[l] / PPD == d && rng.below(2)) rem.push_back(l);
                }
            if (rem.size() > 8) { for (int i = 1; i < (int)rem.size(); i++) swap(rem[i], rem[1 + rng.below(i)]); rem.resize(8); }
        }
        if (rem.size() < 1 || rem.size() > 12) return false;
        oldT.clear(); oldR.clear();
        for (int l : rem) { oldT.push_back(S.lt[l]); oldR.push_back(S.lr[l]); }
        for (int l : rem) S.remove(l);
        for (int i = (int)rem.size() - 1; i > 0; i--) {
            int j = rng.below(i + 1);
            swap(rem[i], rem[j]); swap(oldT[i], oldT[j]); swap(oldR[i], oldR[j]);
        }
        for (int l : rem) {
            int c = in.lectCourse[l];
            double best = 1e300; int bt = -1, br = -1, ties = 0;
            for (int t = 0; t < T; t++) {
                if (!in.avail[c * T + t]) continue;
                double pp = periodPart(in, S, l, t, W);
                if (pp > best) continue;
                // best free room at t
                int rb = -1, rs = INT_MAX;
                const int* ord = &in.roomOrder[(size_t)c * R];
                for (int i = 0; i < R; i++) {
                    int r = ord[i], cp = in.capPen[c * R + r];
                    if (cp >= rs) break;
                    if (S.roomAt[t * R + r] >= 0) continue;
                    int sc = cp + (S.crc[c * R + r] == 0 && S.nr[c] > 0 ? 1 : 0);
                    if (sc < rs) { rs = sc; rb = r; }
                }
                if (rb < 0) continue;
                double v = pp + rs;
                if (v < best) { best = v; bt = t; br = rb; ties = 1; }
                else if (v == best && rng.below(++ties) == 0) { bt = t; br = rb; }
            }
            if (bt < 0) { // cannot place: restore everything
                for (int x : rem) if (S.lt[x] >= 0) S.remove(x);
                for (size_t i = 0; i < rem.size(); i++) S.insert(rem[i], oldT[i], oldR[i]);
                return false;
            }
            if (CHECK_DELTA) {
                double before = W * S.hard() + S.soft;
                S.insert(l, bt, br);
                double after = W * S.hard() + S.soft;
                if (fabs(after - before - best) > 1e-6) {
                    fprintf(stderr, "LNS DELTA MISMATCH %.3f vs %.3f\n", after - before, best);
                    exit(3);
                }
            } else S.insert(l, bt, br);
        }
        return true;
    }
    void undo(State& S) {
        for (int x : rem) S.remove(x);
        for (size_t i = 0; i < rem.size(); i++) S.insert(rem[i], oldT[i], oldR[i]);
    }
};

// Course-room move: all lectures of a course go to room r; a lecture occupying
// r at one of those periods takes the moved lecture's old room (same period).
struct CourseRoom {
    vector<int> ls, lr0, bs;
    bool apply(const Instance& in, State& S, int c, int r) {
        const int R = in.R;
        ls.clear(); lr0.clear(); bs.clear();
        for (int k = 0; k < in.nlect[c]; k++) {
            int l = in.firstLect[c] + k;
            if (S.lr[l] == r) continue;
            int b = S.roomAt[S.lt[l] * R + r];
            if (b >= 0 && in.lectCourse[b] == c) return false;
            ls.push_back(l); lr0.push_back(S.lr[l]); bs.push_back(b);
        }
        if (ls.empty()) return false;
        for (size_t i = 0; i < ls.size(); i++) {
            int l = ls[i], t = S.lt[l], b = bs[i];
            S.remove(l);
            if (b >= 0) S.remove(b);
            S.insert(l, t, r);
            if (b >= 0) S.insert(b, t, lr0[i]);
        }
        return true;
    }
    void undo(const Instance& in, State& S, int r) {
        (void)in;
        for (int i = (int)ls.size() - 1; i >= 0; i--) {
            int l = ls[i], t = S.lt[l], b = bs[i];
            S.remove(l);
            if (b >= 0) S.remove(b);
            S.insert(l, t, lr0[i]);
            if (b >= 0) S.insert(b, t, r);
        }
    }
};

static void anneal(const Instance& in, State& S, Rng& rng, double tStop, const Params& P,
                   vector<int>& bestT, vector<int>& bestR, long& bestCost) {
    const int T = in.T, R = in.R;
    long iter = 0, lastImp = 0;
    double nextTrace = 0;
    double t0 = P.t0, tend = P.tend;
    double start = elapsed();
    double span = max(1e-3, tStop - start);
    double temp = t0;
    double Wd = P.hardW;
    double cur = Wd * S.hard() + S.soft;
    // run-best feasible state: restored if the search gets stuck infeasible at the hard-weight cap (tight
    // instances started feasible at the low weight can trade into a basin with a conflict they never leave)
    double floorW = P.hardW;
    vector<int> rbT, rbR;
    long rbSoft = LONG_MAX;
    auto noteFeasible = [&]() { if (S.hard() == 0 && S.soft < rbSoft) { rbSoft = S.soft; rbT = S.lt; rbR = S.lr; } };
    noteFeasible();
    Kempe kc;
    Lns lns;
    CourseRoom crm;
    double pLnsNow = P.pLns;
    while (true) {
        if ((iter & 1023) == 0) {
            double e = elapsed();
            if (e >= tStop) break;
            if (P.giveUpAt > 0 && e >= P.giveUpAt && bestCost == LONG_MAX) { gaveUp = true; break; }
            double frac = (e - start) / span;
            if (P.maxIters > 0) {
                if (iter >= P.maxIters) break;
                frac = (double)iter / P.maxIters;
            }
            temp = t0 * pow(tend / t0, frac);
            if (P.pLnsEnd >= 0) pLnsNow = P.pLns + (P.pLnsEnd - P.pLns) * frac;
            if (TRACE && frac >= nextTrace) {
                fprintf(stderr, "trace frac=%.2f temp=%.3f W=%.1f hard=%ld soft=%ld best=%ld\n", frac, temp, Wd, S.hard(), S.soft, bestCost);
                nextTrace += 0.05;
            }
            // adaptive hard weight: grows while infeasible, decays to the floor when feasible
            if (S.hard() > 0) Wd = min(1e5, Wd * (1.0 + P.wEps));
            else Wd = max(floorW, Wd * (1.0 - P.wEps));
            // safety: no feasible timetable yet in the second half -> raise it faster
            if (frac > 0.5 && bestCost == LONG_MAX) Wd = min(1e5, Wd * 1.05);
            if (S.hard() > 0 && Wd >= 1e5 && rbSoft != LONG_MAX) {
                S.init(in);
                for (int l = 0; l < in.L; l++) S.insert(l, rbT[l], rbR[l]);
                floorW = min(1e5, floorW * 4); Wd = floorW;
            }
            cur = Wd * S.hard() + S.soft;
        }
        iter++;
        int a = rng.below(in.L);
        int ca = in.lectCourse[a];
        int t1 = S.lt[a], r1 = S.lr[a];
        int t2, r2;
        double u = rng.uni();
        if (u < pLnsNow) {
            int mode = rng.below(P.lnsModes > 7 ? 4 : 3);
            if (!((P.lnsModes >> mode) & 1)) continue;
            if (!lns.apply(in, S, rng, Wd, mode)) continue;
            double nc = Wd * S.hard() + S.soft;
            double delta = nc - cur;
            if (delta <= 0 || rng.uni() < exp(-delta / (temp * P.lnsTmul))) {
                cur = nc;
                noteFeasible(); if (S.hard() == 0 && S.soft < bestCost) { bestCost = S.soft; bestT = S.lt; bestR = S.lr; lastImp = iter; }
            } else lns.undo(S);
            continue;
        }
        u -= pLnsNow;
        if (u < P.pCourseRoom) {
            int r = rng.below(R);
            if (!crm.apply(in, S, ca, r)) continue;
            double nc = Wd * S.hard() + S.soft;
            double delta = nc - cur;
            if (delta <= 0 || rng.uni() < exp(-delta / temp)) {
                cur = nc;
                noteFeasible(); if (S.hard() == 0 && S.soft < bestCost) { bestCost = S.soft; bestT = S.lt; bestR = S.lr; lastImp = iter; }
            } else crm.undo(in, S, r);
            continue;
        }
        u -= P.pCourseRoom;
        if (u < P.pKempe) {
            t2 = rng.below(T);
            if (t2 == t1 || !kc.apply(in, S, a, t2)) continue;
            double nc = Wd * S.hard() + S.soft;
            double delta = nc - cur;
            if (delta <= 0 || rng.uni() < exp(-delta / temp)) {
                cur = nc;
                noteFeasible(); if (S.hard() == 0 && S.soft < bestCost) { bestCost = S.soft; bestT = S.lt; bestR = S.lr; lastImp = iter; }
            } else kc.undo(S);
            continue;
        }
        if (u < P.pKempe + P.pRoomMove) {
            t2 = t1; r2 = rng.below(R);
            if (r2 == r1) continue;
        } else {
            t2 = rng.below(T);
            if (t2 == t1 || !in.avail[ca * T + t2]) continue;
            r2 = rng.uni() < P.pKeepRoom ? r1 : rng.below(R);
        }
        int b = S.roomAt[t2 * R + r2];
        if (b >= 0) {
            int cb = in.lectCourse[b];
            if (cb == ca) continue;
            if (t1 != t2 && !in.avail[cb * T + t1]) continue;
        }
        long dConf, dSoft;
        S.deltaMove(a, t2, r2, b, dConf, dSoft);
        double delta = Wd * dConf + dSoft;
        if (delta <= 0 || rng.uni() < exp(-delta / temp)) {
            long oc = S.hard(), os = S.soft;
            S.remove(a);
            if (b >= 0) S.remove(b);
            S.insert(a, t2, r2);
            if (b >= 0) S.insert(b, t1, r1);
            if (CHECK_DELTA && (S.hard() - oc != dConf || S.soft - os != dSoft)) {
                fprintf(stderr, "DELTA MISMATCH conf %ld/%ld soft %ld/%ld a=%d b=%d t %d->%d r %d->%d\n",
                        S.hard() - oc, dConf, S.soft - os, dSoft, a, b, t1, t2, r1, r2);
                exit(3);
            }
            cur = Wd * S.hard() + S.soft;
            noteFeasible(); if (S.hard() == 0 && S.soft < bestCost) {
                bestCost = S.soft;
                bestT = S.lt; bestR = S.lr;
                lastImp = iter;
            }
        }
    }
    fprintf(stderr, "check full soft=%ld\n", S.fullSoft());
    fprintf(stderr, "last improvement at %.3f of iters\n", (double)lastImp / max(1L, iter));
    fprintf(stderr, "anneal: %ld iters, cur hard=%ld soft=%ld best=%ld\n", iter, S.hard(), S.soft, bestCost);
}

// independent hard-constraint count with validator semantics (0 = feasible)
static long fullHard(const Instance& in, const vector<int>& lt, const vector<int>& lr) {
    long v = 0;
    vector<int> occ((size_t)in.C * in.T, 0), room((size_t)in.T * in.R, 0);
    for (int l = 0; l < in.L; l++) {
        int c = in.lectCourse[l], t = lt[l], r = lr[l];
        if (t < 0 || t >= in.T || r < 0 || r >= in.R) { v++; continue; }
        if (occ[(size_t)c * in.T + t]++) v++;           // duplicate entry -> missing lecture
        if (!in.avail[(size_t)c * in.T + t]) v++;
        if (room[(size_t)t * in.R + r]++) v++;
    }
    for (int a = 0; a < in.C; a++)
        for (int b : in.nbr[a])
            if (b > a)
                for (int t = 0; t < in.T; t++)
                    if (occ[(size_t)a * in.T + t] && occ[(size_t)b * in.T + t]) v++;
    return v;
}

static void printSolution(const Instance& in, const vector<int>& lt, const vector<int>& lr) {
    string out;
    out.reserve(in.L * 32);
    for (int l = 0; l < in.L; l++) {
        int c = in.lectCourse[l];
        out += in.cname[c]; out += ' ';
        out += in.rname[lr[l]]; out += ' ';
        out += to_string(lt[l] / in.PPD); out += ' ';
        out += to_string(lt[l] % in.PPD); out += '\n';
    }
    fwrite(out.data(), 1, out.size(), stdout);
    fflush(stdout);
}

static int evalMode(const char* instPath, const char* solPath) {
    ifstream fi(instPath);
    Instance in;
    if (!readInstance(fi, in)) { fprintf(stderr, "bad instance\n"); return 1; }
    State S; S.init(in);
    unordered_map<string, int> ci, ri;
    for (int c = 0; c < in.C; c++) ci[in.cname[c]] = c;
    for (int r = 0; r < in.R; r++) ri[in.rname[r]] = r;
    vector<int> next(in.C, 0), first(in.C, 0);
    for (int l = in.L - 1; l >= 0; l--) first[in.lectCourse[l]] = l;
    ifstream fs(solPath);
    string c, r; int d, p;
    while (fs >> c >> r >> d >> p) {
        int ic = ci[c], ir = ri[r];
        int l = first[ic] + next[ic]++;
        S.insert(l, d * in.PPD + p, ir);
    }
    long cap, mw, cp, st;
    long full = S.fullSoft(&cap, &mw, &cp, &st);
    printf("conflicts=%ld incSoft=%ld fullSoft=%ld (cap %ld mwd %ld cc %ld st %ld)\n", S.conflicts, S.soft, full, cap, mw, cp, st);
    return 0;
}

int main(int argc, char** argv) {
    T_START = chrono::steady_clock::now();
    if (getenv("CTT_CPUCLOCK")) USE_CPU_CLOCK = true;
    if (argc >= 4 && string(argv[1]) == "--eval") return evalMode(argv[2], argv[3]);
    ios::sync_with_stdio(false);
    double limit = 240.0;
    if (const char* e = getenv("CTT_TIME_LIMIT")) { double v = atof(e); if (v > 0) limit = v; }
    double tStop = limit * 0.88;
    if (const char* e = getenv("CTT_STOP")) { double v = atof(e); if (v > 0) tStop = v; }
    uint64_t seed = 12345;
    if (const char* e = getenv("CTT_SEED")) seed = strtoull(e, nullptr, 10);
    Params P;
    CHECK_DELTA = getenv("CTT_CHECKDELTA") != nullptr;
    TRACE = getenv("CTT_TRACE") != nullptr;
    if (const char* e = getenv("CTT_T0")) P.t0 = atof(e);
    if (const char* e = getenv("CTT_TEND")) P.tend = atof(e);
    if (const char* e = getenv("CTT_HW")) P.hardW = atoi(e);
    if (const char* e = getenv("CTT_PKEEP")) P.pKeepRoom = atof(e);
    if (const char* e = getenv("CTT_PROOM")) P.pRoomMove = atof(e);
    if (const char* e = getenv("CTT_PKEMPE")) P.pKempe = atof(e);
    if (const char* e = getenv("CTT_PLNS")) P.pLns = atof(e);
    if (const char* e = getenv("CTT_PLNSEND")) P.pLnsEnd = atof(e);
    if (const char* e = getenv("CTT_PCR")) P.pCourseRoom = atof(e);
    if (const char* e = getenv("CTT_LNSTMUL")) P.lnsTmul = atof(e);
    if (const char* e = getenv("CTT_LNSMODES")) P.lnsModes = atoi(e);
    if (const char* e = getenv("CTT_WEPS")) P.wEps = atof(e);
    if (const char* e = getenv("CTT_ITERS")) P.maxIters = atol(e);

    Instance in;
    if (!readInstance(cin, in)) { fprintf(stderr, "cannot parse instance\n"); return 1; }
    if (in.L == 0) return 0;
    if ((long)in.L > (long)in.T * in.R) {
        // more lectures than (period, room) slots: no feasible timetable exists; print a complete one anyway
        fprintf(stderr, "WARNING: more lectures than slots\n");
        vector<int> lt(in.L), lr(in.L);
        for (int l = 0; l < in.L; l++) { lt[l] = l % in.T; lr[l] = (l / in.T) % in.R; }
        printSolution(in, lt, lr);
        return 0;
    }
    Rng rng(seed);
    if (const char* e = getenv("CTT_IFSTEST")) {   // experiments only: success times of IFS attempts with a fixed cap
        double cap = atof(e); int okc = 0;
        for (int a = 0; a < 20; a++) {
            State S2; S2.init(in); double t0 = elapsed();
            bool ok = constructIFS(in, S2, rng, t0 + cap);
            okc += ok; fprintf(stderr, "%s%.2f ", ok ? "" : "x", elapsed() - t0);
        }
        fprintf(stderr, "\nIFS cap %.1f: %d/20 ok\n", cap, okc);
        return 0;
    }
    State S; S.init(in);
    bool ifsOk = buildStart(in, S, rng, 0.15 * tStop);
    fprintf(stderr, "construct: conf=%ld soft=%ld avail=%d t=%.2f\n", S.conflicts, S.soft, (int)availOk(in, S), elapsed());

    vector<int> bestT = S.lt, bestR = S.lr;
    long bestCost = (S.hard() == 0) ? S.soft : LONG_MAX;
    // independent annealing runs: the time (and iteration) budget is split evenly. Once a feasible timetable
    // exists, each further run starts from a fresh randomised construction; while none exists, the search
    // continues from the current state. anneal() keeps the overall best feasible timetable.
    int runs = 6;
    if (const char* e = getenv("CTT_RUNS")) runs = max(1, atoi(e));
    double eliteT = 0.25;   // >0: last run restarts from the best timetable with t0 * eliteT
    if (const char* e = getenv("CTT_ELITE")) eliteT = atof(e);
    int nElite = 1;      // number of final runs that restart from the best timetable
    if (const char* e = getenv("CTT_NELITE")) nElite = max(0, atoi(e));
    double tRun0 = elapsed();
    long itersAll = P.maxIters;
    for (int k = 0; k < runs; k++) {
        Params Pk = P;
        if (k > 0 && k >= runs - nElite && eliteT > 0 && bestCost != LONG_MAX) {
            // last run: intensify from the best timetable so far at a lower start temperature
            S.init(in);
            for (int l = 0; l < in.L; l++) S.insert(l, bestT[l], bestR[l]);
            Pk.t0 = P.t0 * eliteT;
        } else if (k > 0 && bestCost != LONG_MAX) buildStart(in, S, rng, ifsOk ? 0.02 * tStop : 0.0);
        if (itersAll > 0) Pk.maxIters = max(1L, itersAll / runs);
        anneal(in, S, rng, tRun0 + (tStop - tRun0) * (k + 1) / runs, Pk, bestT, bestR, bestCost);
        fprintf(stderr, "run %d done best=%ld t=%.2f\n", k, bestCost, elapsed());
        if (bestCost == LONG_MAX && elapsed() > 0.4 * tStop) break;   // no feasible timetable yet: repair now
    }
    if (bestCost == LONG_MAX) {
        // second chance for the conflict-free construction (it solved every tight planted instance I tried
        // where the penalty search failed), up to 0.45 L; on success anneal from it until the stop time
        double until = max(elapsed() + 1.0, limit * 0.45);
        State S2;
        bool ok = false;
        for (int a = 0; elapsed() < until && !ok; a++) { S2.init(in); ok = constructIFS(in, S2, rng, min(until, elapsed() + 2.0 * (a + 1))); }
        fprintf(stderr, "second IFS phase: %s t=%.2f\n", ok ? "feasible" : "failed", elapsed());
        if (ok) {
            S = S2; bestCost = S.soft; bestT = S.lt; bestR = S.lr;
            if (elapsed() < tStop) { Params Pk = P; Pk.maxIters = 0; anneal(in, S, rng, tStop, Pk, bestT, bestR, bestCost); }
        }
    }
    if (bestCost == LONG_MAX) {
        // emergency repair: conflicts dominate, low temperature, until 60% of the limit; the launcher's
        // CPSolver fallback gets the remaining time if this fails too
        Params Q = P; Q.hardW = 1000; Q.t0 = 3.0; Q.tend = 0.5; Q.pKempe = max(P.pKempe, 0.2); Q.maxIters = 0;
        fprintf(stderr, "repair phase\n");
        anneal(in, S, rng, max(elapsed() + 1.0, limit * 0.6), Q, bestT, bestR, bestCost);
    }
    if (bestCost == LONG_MAX) { fprintf(stderr, "no feasible solution: exit 3 for the fallback\n"); return 3; }
    long hv = fullHard(in, bestT, bestR);
    if (hv) { fprintf(stderr, "WARNING: best has %ld hard violations (full check): exit 4\n", hv); return 4; }
    printSolution(in, bestT, bestR);
    fprintf(stderr, "best=%ld time=%.2f\n", bestCost, elapsed());
    return 0;
}
