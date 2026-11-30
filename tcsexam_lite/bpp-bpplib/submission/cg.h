// Column generation for the cutting-stock LP relaxation of bin packing, and an LP-guided
// diving heuristic (fix patterns of the LP solution, re-solve, repeat).
// Included from solver.cpp (uses the globals n, C, w, LB, publish, elapsed, gStop, gDeadline).
#pragma once
#include <map>
#include <unordered_map>

// a[k] -= f * b[k]; compiled for AVX2 and baseline, chosen at run time
__attribute__((target_clones("avx2", "default")))
static void axpyNeg(double* __restrict a, const double* __restrict b, double f, int len) {
    for (int k = 0; k < len; ++k) a[k] -= f * b[k];
}

struct CGSolver {
    // item types (distinct sizes, descending)
    int T;
    vector<ll> ts;
    vector<int> td;
    vector<vector<int>> titems;
    // column pool: pattern = sorted list of (type, count)
    vector<vector<pair<int, int>>> pool;
    unordered_map<string, int> poolIdx;
    mt19937_64 rng;
    bool pricingExact = true;
    double lastLP = 0;
    double stopAbove = -1;   // >= 0: stop the LP as soon as it decides "bound > stopAbove" or "z <= stopAbove"
    int earlyStop = 0;
    double candNoise = getenv("BPP_NOISE") ? atof(getenv("BPP_NOISE")) : 1e-3;
    int maxDisc = getenv("BPP_MAXDISC") ? atoi(getenv("BPP_MAXDISC")) : 6;
    bool exactFill = false;
    int rootTarget = -1, rcTried = -1;
    double rootZ = 0, rootBound = 0;
    bool rootExact = false, rootFill = false, rootYValid = false;
    vector<pair<int, double>> rootX;
    vector<double> rootY;
    double rcMaxGap = 1.0;
    int rcLastTarget = -1;
    double rcSlice = 0.3;
    bool rcEnable = getenv("BPP_RC") ? atoi(getenv("BPP_RC")) != 0 : true;
    vector<double> lastY;       // duals of the last LP solved to optimality, per type
    bool lastYValid = false;
    bool lastExact = false;     // root LP was solved in exact mode (its bound only refutes the target)     // set per LP: price only patterns that fill a bin exactly
    bool exactModeOK = getenv("BPP_EXACT") ? atoi(getenv("BPP_EXACT")) != 0 : true;
    double gapTol = getenv("BPP_GAPTOL") ? atof(getenv("BPP_GAPTOL")) : 0.0;
    bool useDOI = getenv("BPP_DOI") ? atoi(getenv("BPP_DOI")) != 0 : true;
    bool kpThresh = getenv("BPP_KPT") ? atoi(getenv("BPP_KPT")) != 0 : true;
    bool devex = getenv("BPP_DEVEX") ? atoi(getenv("BPP_DEVEX")) != 0 : false;
    bool centerWC = getenv("BPP_WC") ? atoi(getenv("BPP_WC")) != 0 : false;
    bool earlyMode = getenv("BPP_EARLY") ? atoi(getenv("BPP_EARLY")) != 0 : false;
    double smoothAlpha = getenv("BPP_ALPHA") ? atof(getenv("BPP_ALPHA")) : 0.0;
    int poolPivMax = getenv("BPP_POOLPIV") ? atoi(getenv("BPP_POOLPIV")) : 0;
    int poolRun = 0;
    bool verbose = getenv("BPP_VERBOSE") != nullptr;
    double dualBound = 0;
    bool perturb = getenv("BPP_NOPERT") == nullptr;
    double pertMag = getenv("BPP_PERT") ? atof(getenv("BPP_PERT")) : 0.0;
    double kpTime = 0;
    long long kpNodes = 0; long long kpCalls = 0, totPivots = 0;

    CGSolver(uint64_t seed) : rng(seed) {
        vector<int> ord(n);
        iota(ord.begin(), ord.end(), 0);
        stable_sort(ord.begin(), ord.end(), [](int a, int b) { return w[a] > w[b]; });
        for (int i : ord) {
            if (ts.empty() || ts.back() != w[i]) { ts.push_back(w[i]); td.push_back(0); titems.push_back({}); }
            td.back()++;
            titems.back().push_back(i);
        }
        T = (int)ts.size();
    }

    // add the bin patterns of a full solution to the column pool
    void seedFromAssign(const vector<int>& assign) {
        vector<int> typeOf(n);
        for (int t = 0; t < T; ++t)
            for (int i : titems[t]) typeOf[i] = t;
        int nb = 0;
        for (int b : assign) nb = max(nb, b + 1);
        vector<vector<int>> cnt(nb);
        for (int i = 0; i < n; ++i) cnt[assign[i]].push_back(typeOf[i]);
        for (auto& v : cnt) {
            sort(v.begin(), v.end());
            vector<pair<int, int>> p;
            for (int t : v) {
                if (!p.empty() && p.back().first == t) p.back().second++;
                else p.push_back({t, 1});
            }
            if (!p.empty()) addCol(p);
        }
    }

    int addCol(const vector<pair<int, int>>& p) {
        string key((const char*)p.data(), p.size() * sizeof(pair<int, int>));
        auto it = poolIdx.find(key);
        if (it != poolIdx.end()) return it->second;
        pool.push_back(p);
        poolIdx[key] = (int)pool.size() - 1;
        return (int)pool.size() - 1;
    }

    // ---------- pricing: bounded knapsack, max sum y_t a_t s.t. sum ts a_t <= C, a_t <= d_t ----------
    // rows: active types (global ids), y: duals per row, dd: bounds per row.
    double knapsack(const vector<int>& rows, const vector<double>& y, const vector<int>& dd,
                    vector<pair<int, int>>& best, double minVal = 0.0) {
        best.clear();
        // candidate rows with positive dual
        vector<int> cand;
        for (size_t i = 0; i < rows.size(); ++i)
            if (y[i] > 1e-12 && dd[i] > 0) cand.push_back((int)i);
        if (cand.empty()) return 0;
        // DP if small enough
        ll splitCnt = 0;
        for (int i : cand) {
            int b = min<ll>(dd[i], C / ts[rows[i]]);
            int k = 1;
            while (b > 0) { int t = min(k, b); splitCnt++; b -= t; k <<= 1; }
        }
        if ((double)splitCnt * (double)(C + 1) <= 3e7) {
            // 0/1 knapsack over split items
            vector<int> sRow;
            vector<int> sCnt;
            for (int i : cand) {
                int b = min<ll>(dd[i], C / ts[rows[i]]);
                int k = 1;
                while (b > 0) { int t = min(k, b); sRow.push_back(i); sCnt.push_back(t); b -= t; k <<= 1; }
            }
            int m = (int)sRow.size();
            // exact mode: only patterns filling the bin exactly (dp = -inf for unreachable sums)
            const double NEG = -1e18;
            vector<double> dp(C + 1, exactFill ? NEG : 0.0);
            dp[0] = 0.0;
            int W = (int)((C + 1 + 63) / 64);
            vector<uint64_t> take((size_t)m * W, 0);
            for (int j = 0; j < m; ++j) {
                ll wt = ts[rows[sRow[j]]] * sCnt[j];
                double pf = y[sRow[j]] * sCnt[j];
                uint64_t* tk = &take[(size_t)j * W];
                for (ll c = C; c >= wt; --c) {
                    if (dp[c - wt] <= NEG / 2) continue;
                    double v = dp[c - wt] + pf;
                    if (v > dp[c] + 1e-12) { dp[c] = v; tk[c >> 6] |= 1ULL << (c & 63); }
                }
            }
            // reconstruct
            vector<int> cnt(rows.size(), 0);
            ll c = C;
            if (exactFill && dp[C] <= NEG / 2) return 0;  // no exact pattern
            for (int j = m - 1; j >= 0; --j) {
                if (take[(size_t)j * W + (c >> 6)] >> (c & 63) & 1) {
                    cnt[sRow[j]] += sCnt[j];
                    c -= ts[rows[sRow[j]]] * sCnt[j];
                }
            }
            double val = 0;
            for (size_t i = 0; i < rows.size(); ++i)
                if (cnt[i]) { best.push_back({rows[i], cnt[i]}); val += y[i] * cnt[i]; }
            sort(best.begin(), best.end());
            return val;
        }
        // branch and bound (types sorted by efficiency)
        sort(cand.begin(), cand.end(), [&](int a, int b) { return y[a] / ts[rows[a]] > y[b] / ts[rows[b]]; });
        int m = (int)cand.size();
        vector<double> py(m);
        vector<ll> pw(m);
        vector<int> pb(m);
        for (int j = 0; j < m; ++j) { py[j] = y[cand[j]]; pw[j] = ts[rows[cand[j]]]; pb[j] = dd[cand[j]]; }
        // minimum weight suffix (to stop early when nothing fits)
        vector<ll> minW(m + 1, LLONG_MAX);
        for (int j = m - 1; j >= 0; --j) minW[j] = min(minW[j + 1], pw[j]);
        vector<int> cur(m, 0), bestCnt(m, 0);
        double bestVal = minVal;  // only patterns better than minVal are of interest
        long long nodes = 0;
        const long long NODE_LIMIT = 3000000;
        bool aborted = false;
        // iterative DFS
        std::function<void(int, ll, double)> dfs = [&](int j, ll rem, double val) {
            if (val > bestVal + 1e-12 && (!exactFill || rem == 0)) { bestVal = val; bestCnt = cur; }
            if (j >= m || rem < minW[j]) return;
            if (++nodes > NODE_LIMIT) { aborted = true; return; }
            // bound: fractional greedy from j
            double bnd = val;
            ll r2 = rem;
            for (int k = j; k < m && r2 > 0; ++k) {
                ll take = min<ll>(pb[k], r2 / pw[k]);
                bnd += take * py[k];
                r2 -= take * pw[k];
                if (take < pb[k]) { bnd += py[k] * (double)r2 / pw[k]; break; }
            }
            if (bnd <= bestVal + 1e-9) return;
            int mx = (int)min<ll>(pb[j], rem / pw[j]);
            for (int c = mx; c >= 0; --c) {
                cur[j] = c;
                dfs(j + 1, rem - c * pw[j], val + c * py[j]);
                if (aborted) break;
            }
            cur[j] = 0;
        };
        dfs(0, C, 0.0);
        kpNodes += nodes;
        if (aborted) pricingExact = false;
        for (int j = 0; j < m; ++j)
            if (bestCnt[j]) best.push_back({rows[cand[j]], bestCnt[j]});
        sort(best.begin(), best.end());
        if (best.empty()) return min(minVal, bestVal);  // nothing above minVal: max <= minVal
        return bestVal;
    }

    // ---------- LP (solved from scratch): min sum x_p s.t. sum_p a_tp x_p >= d_t (active types) ----------
    // returns LP value; xOut = list of (pool id, value) with value > 0; dualBound = y.d (valid if pricing exact)
    bool solveLP(const vector<int>& d, double& z, vector<pair<int, double>>& xOut, double deadline) {
        vector<int> rows;
        vector<int> rowOf(T, -1);
        for (int t = 0; t < T; ++t)
            if (d[t] > 0) { rowOf[t] = (int)rows.size(); rows.push_back(t); }
        int r = (int)rows.size();
        xOut.clear();
        dualBound = 0;
        if (r == 0) { z = 0; return true; }
        vector<int> dd(r);
        for (int i = 0; i < r; ++i) dd[i] = d[rows[i]];
        vector<double> rhs(r);
        for (int i = 0; i < r; ++i) rhs[i] = dd[i] + (perturb ? pertMag * (double)(rng() % 1000 + 1) / 1000.0 : 0.0);
        auto valid = [&](int pid) {
            for (auto& e : pool[pid]) if (e.second > d[e.first]) return false;
            return true;
        };
        vector<int> loc;
        for (int p = 0; p < (int)pool.size(); ++p)
            if (valid(p)) loc.push_back(p);
        size_t poolBefore = pool.size();
        vector<int> basis(r);
        vector<double> Binv((size_t)r * r, 0.0), xB(r);
        for (int i = 0; i < r; ++i) {
            int k = (int)min<ll>(dd[i], C / ts[rows[i]]);
            int pid = addCol({{rows[i], k}});
            basis[i] = pid;
            Binv[(size_t)i * r + i] = 1.0 / k;
            xB[i] = rhs[i] / k;
        }
        for (size_t p = poolBefore; p < pool.size(); ++p)
            if (valid((int)p)) loc.push_back((int)p);
        auto colEntries = [&](int code, vector<pair<int, double>>& e) {
            e.clear();
            if (code < 0) {
                int c = -code - 1;
                if (c < r) { e.push_back({c, -1.0}); return; }
                // dual-optimal inequality column: a unit of the larger size (row c-r) covers the next smaller size
                c -= r;
                e.push_back({c, -1.0});
                e.push_back({c + 1, 1.0});
                return;
            }
            for (auto& q : pool[code]) {
                int ri = rowOf[q.first];
                if (ri >= 0) e.push_back({ri, (double)q.second});
            }
        };
        auto cost = [&](int code) { return code < 0 ? 0.0 : 1.0; };
        vector<double> y(r), u(r), ysep(r), center(r, 0.0);
        bool haveCenter = false;
        double bestLB = 0;
        vector<double> dvW(pool.size(), 1.0), dvS(r, 1.0);  // Devex reference weights
        bool yValid = false;
        if (centerWC && smoothAlpha > 0) {
            // y = w/C is dual feasible (Farley bound = L1); it is optimal when LP = sum/C
            double num = 0;
            for (int i = 0; i < r; ++i) { center[i] = (double)ts[rows[i]] / (double)C; num += dd[i] * center[i]; }
            haveCenter = true;
            bestLB = num;
        }
        earlyStop = 0;
        vector<pair<int, double>> ent;
        vector<pair<int, int>> kp;
        int pivots = 0;
        auto refactor = [&]() {
            vector<double> M((size_t)r * r, 0.0);
            for (int j = 0; j < r; ++j) {
                colEntries(basis[j], ent);
                for (auto& e : ent) M[(size_t)e.first * r + j] = e.second;
            }
            vector<double> I((size_t)r * r, 0.0);
            for (int i = 0; i < r; ++i) I[(size_t)i * r + i] = 1;
            for (int c = 0; c < r; ++c) {
                int pr = c;
                for (int i = c + 1; i < r; ++i)
                    if (fabs(M[(size_t)i * r + c]) > fabs(M[(size_t)pr * r + c])) pr = i;
                if (fabs(M[(size_t)pr * r + c]) < 1e-12) return false;
                if (pr != c)
                    for (int k = 0; k < r; ++k) {
                        swap(M[(size_t)pr * r + k], M[(size_t)c * r + k]);
                        swap(I[(size_t)pr * r + k], I[(size_t)c * r + k]);
                    }
                double pv = M[(size_t)c * r + c];
                for (int k = 0; k < r; ++k) { M[(size_t)c * r + k] /= pv; I[(size_t)c * r + k] /= pv; }
                for (int i = 0; i < r; ++i) {
                    if (i == c) continue;
                    double f = M[(size_t)i * r + c];
                    if (f == 0) continue;
                    axpyNeg(&M[(size_t)i * r + c], &M[(size_t)c * r + c], f, r - c);
                    axpyNeg(&I[(size_t)i * r], &I[(size_t)c * r], f, r);
                }
            }
            Binv.swap(I);
            for (int i = 0; i < r; ++i) {
                double s = 0;
                for (int k = 0; k < r; ++k) s += Binv[(size_t)i * r + k] * rhs[k];
                xB[i] = max(0.0, s);
            }
            return true;
        };
        int iterGuard = 0;
        while (true) {
            if (++iterGuard % 32 == 0 && (gStop.load() || elapsed() > deadline)) return false;
            if (verbose && iterGuard % 2000 == 0)
            {
                double zz = 0, mn = 0; int nz = 0;
                for (int i = 0; i < r; ++i) { if (basis[i] >= 0) zz += xB[i]; mn = min(mn, xB[i]); nz += xB[i] < 1e-9; }
                fprintf(stderr, "    lp r=%d it=%d kp=%lld (%.2fs) pool=%zu t=%.2f z=%.6f lb=%.6f zeros=%d\n", r, iterGuard, kpCalls, kpTime, pool.size(), elapsed(), zz, bestLB, nz);
            }
            if (!yValid) {
                for (int k = 0; k < r; ++k) y[k] = 0;
                for (int i = 0; i < r; ++i) {
                    double cb = cost(basis[i]);
                    if (cb == 0) continue;
                    const double* row = &Binv[(size_t)i * r];
                    for (int k = 0; k < r; ++k) y[k] += cb * row[k];
                }
                yValid = true;
            }
            int enter = INT_MIN;
            double bestRc = -1e-9;
            double bestScore = 0;
            if (devex && dvW.size() < pool.size()) dvW.resize(pool.size(), 1.0);
            for (int i = 0; i < r; ++i)
                if (y[i] < -1e-9) {
                    double sc = devex ? y[i] * y[i] / dvS[i] : -y[i];
                    if (sc > bestScore) { bestScore = sc; bestRc = y[i]; enter = -(i + 1); }
                }
            if (useDOI)
                for (int i = 0; i + 1 < r; ++i) {
                    double rc = y[i] - y[i + 1];  // cost 0 - (y[i+1] - y[i])
                    if (rc < -1e-9 && -rc > bestScore) { bestScore = -rc; bestRc = rc; enter = -(r + i + 1); }
                }
            bool forceKp = poolPivMax > 0 && poolRun >= poolPivMax;
            if (!forceKp)
                for (int p : loc) {
                    double s = 1.0;
                    for (auto& q : pool[p]) {
                        int ri = rowOf[q.first];
                        if (ri >= 0) s -= y[ri] * q.second;
                    }
                    if (s < -1e-9) {
                        double sc = devex ? s * s / dvW[p] : -s;
                        if (sc > bestScore) { bestScore = sc; bestRc = s; enter = p; }
                    }
                }
            if (enter >= 0) ++poolRun;
            if (forceKp && enter < 0) {
                poolRun = 0;
                double v = knapsack(rows, y, dd, kp);
                kpCalls++;
                if (v > 1.0 + 1e-9) {
                    int pid = addCol(kp);
                    bool have = false;
                    for (int q2 : loc) if (q2 == pid) { have = true; break; }
                    if (!have) loc.push_back(pid);
                    bool basic = false;
                    for (int i = 0; i < r; ++i) if (basis[i] == pid) basic = true;
                    if (!basic) enter = pid;
                }
                if (enter == INT_MIN) continue;  // re-run pool pricing
            } else if (enter == INT_MIN) {
                poolRun = 0;
                // RMP optimal over the pool
                double zr = 0;
                for (int i = 0; i < r; ++i) if (basis[i] >= 0) zr += xB[i];
                if (stopAbove >= 0 && zr <= stopAbove + 1e-7 + gapTol) { earlyStop = 1; break; }
                // Wentges smoothing around the best Farley-bound dual vector
                double alpha = haveCenter ? smoothAlpha : 0.0;
                bool optimal = false;
                while (true) {
                    for (int i = 0; i < r; ++i) ysep[i] = alpha * center[i] + (1 - alpha) * y[i];
                    double tk0 = elapsed();
                    bool exactBefore = pricingExact;
                    pricingExact = true;
                    double v = knapsack(rows, ysep, dd, kp, kpThresh ? 1.0 + 1e-9 : 0.0);
                    bool exactNow = pricingExact;
                    pricingExact = exactBefore && exactNow;
                    kpTime += elapsed() - tk0;
                    kpCalls++;
                    if (exactNow && v > 1e-12) {
                        double num = 0;
                        for (int i = 0; i < r; ++i) num += dd[i] * ysep[i];
                        double lb = num / max(v, 1e-12);
                        if (v < 1.0) lb = num / v;
                        if (lb > bestLB) {
                            bestLB = lb;
                            center = ysep;
                            haveCenter = true;
                        }
                    }
                    if (stopAbove >= 0 && bestLB > stopAbove + 1e-6) { earlyStop = 2; break; }
                    double rcOut = 1.0;
                    for (auto& e : kp) rcOut -= y[rowOf[e.first]] * e.second;
                    if (rcOut < -1e-9) {
                        int pid = addCol(kp);
                        loc.push_back(pid);
                        enter = pid;
                        break;
                    }
                    if (alpha > 0) { alpha = 0; continue; }  // mis-pricing: price at the RMP duals
                    optimal = true;
                    break;
                }
                if (earlyStop || optimal) break;
            }
            colEntries(enter, ent);
            for (int i = 0; i < r; ++i) {
                double s = 0;
                for (auto& e : ent) s += Binv[(size_t)i * r + e.first] * e.second;
                u[i] = s;
            }
            int leave = -1;
            double best = 1e300;
            for (int i = 0; i < r; ++i)
                if (u[i] > 1e-9) {
                    double ratio = xB[i] / u[i];
                    if (ratio < best - 1e-12 || (ratio < best + 1e-12 && leave >= 0 && u[i] > u[leave])) {
                        best = ratio;
                        leave = i;
                    }
                }
            if (leave < 0) return false;
            double pv = u[leave];
            for (int i = 0; i < r; ++i)
                if (i != leave) xB[i] -= best * u[i];
            xB[leave] = best;
            // reduced cost of the entering column at the current duals
            double rcq = cost(enter);
            for (auto& e : ent) rcq -= y[e.first] * e.second;
            double* lr = &Binv[(size_t)leave * r];
            for (int k = 0; k < r; ++k) lr[k] /= pv;
            for (int i = 0; i < r; ++i) {
                if (i == leave || u[i] == 0) continue;
                axpyNeg(&Binv[(size_t)i * r], lr, u[i], r);
            }
            // y' = y + rc_q * (new row `leave` of Binv)
            axpyNeg(y.data(), lr, -rcq, r);
            if (devex) {
                if (dvW.size() < pool.size()) dvW.resize(pool.size(), 1.0);
                double wq = enter < 0 ? dvS[-enter - 1] : dvW[enter];
                for (int p : loc) {
                    double a = 0;
                    for (auto& q : pool[p]) {
                        int ri = rowOf[q.first];
                        if (ri >= 0) a += lr[ri] * q.second;
                    }
                    if (a != 0) dvW[p] = max(dvW[p], a * a * wq);
                }
                for (int i = 0; i < r; ++i) {
                    double a = -lr[i];
                    if (a != 0) dvS[i] = max(dvS[i], a * a * wq);
                }
                int old = basis[leave];
                double wl = max(wq / (pv * pv), 1.0);
                if (old < 0) dvS[-old - 1] = wl; else dvW[old] = wl;
            }
            basis[leave] = enter;
            ++totPivots;
            if (++pivots % 100 == 0) {
                if (!refactor()) return false;
                yValid = false;
            }
        }
        if (earlyStop == 0) {
            for (int i = 0; i < r; ++i) dualBound += y[i] * dd[i];
            dualBound = max(dualBound, bestLB);
            // keep the (unperturbed-feasible) duals per type for reduced-cost enumeration
            lastY.assign(T, 0.0);
            for (int i = 0; i < r; ++i) lastY[rows[i]] = max(0.0, y[i]);
            lastYValid = pricingExact;
        } else { dualBound = bestLB; lastYValid = false; }
        z = 0;
        for (int i = 0; i < r; ++i)
            if (basis[i] >= 0) {
                z += xB[i];
                if (xB[i] > 1e-9) xOut.push_back({basis[i], xB[i]});
            }
        return true;
    }

    // realise a pattern against remaining demands d: slots of an exhausted size are given to the
    // largest smaller size that still has demand (always fits)
    vector<pair<int, int>> fitPattern(const vector<pair<int, int>>& pat, const vector<int>& d) const {
        vector<int> take;  // per slot type
        vector<int> left;
        map<int, int> used;
        vector<pair<int, int>> res;
        for (auto& e : pat)
            for (int c = 0; c < e.second; ++c) {
                int t = e.first;
                while (t < T && d[t] - used[t] <= 0) ++t;
                if (t < T) used[t]++;
            }
        for (auto& kv : used) res.push_back({kv.first, kv.second});
        return res;
    }

    // ---------- reduced-cost enumeration + exact cover ----------
    // With feasible duals y (all patterns have rc = 1 - y.a >= 0) and a packing into `target` bins that
    // uses every item exactly once, sum over its bins of rc = target - y.d =: G. So each bin pattern has
    // rc <= G. Enumerate all such patterns, then search an exact cover of the demands with them.
    vector<vector<pair<int, int>>> enumPats;
    bool enumExact = false;
    int enumTarget = -1;
    vector<double> enumRc;
    bool enumPatterns(const vector<double>& y, double G, size_t cap, double deadline) {
        enumPats.clear();
        enumRc.clear();
        vector<int> ord(T);
        iota(ord.begin(), ord.end(), 0);
        sort(ord.begin(), ord.end(), [&](int a, int b) { return y[a] / ts[a] > y[b] / ts[b]; });
        vector<int> cur(T, 0);
        bool over = false;
        long long work = 0;
        double need = 1.0 - G - 1e-9;  // y.a must reach this
        std::function<void(int, ll, double)> rec = [&](int j, ll rem, double val) {
            if (over) return;
            if (++work % 4096 == 0 && (gStop.load() || elapsed() > deadline)) { over = true; return; }
            if (j == T) {
                if (val >= need && (!enumExact || rem == 0)) {
                    vector<pair<int, int>> p;
                    for (int t = 0; t < T; ++t) if (cur[t]) p.push_back({t, cur[t]});
                    if (!p.empty()) {
                        enumPats.push_back(p);
                        enumRc.push_back(max(0.0, 1.0 - val));
                        if (enumPats.size() > cap) over = true;
                    }
                }
                return;
            }
            // bound: fractional greedy over ord[j..]
            double bnd = val;
            ll r2 = rem;
            for (int k = j; k < T && r2 > 0; ++k) {
                int t = ord[k];
                if (y[t] <= 0) break;
                ll take = min<ll>(td[t], r2 / ts[t]);
                bnd += take * y[t];
                r2 -= take * ts[t];
                if (take < td[t]) { bnd += y[t] * (double)r2 / ts[t]; break; }
            }
            if (bnd < need) return;
            int t = ord[j];
            int mx = (int)min<ll>(td[t], rem / ts[t]);
            for (int c = mx; c >= 0; --c) {
                cur[t] = c;
                rec(j + 1, rem - c * ts[t], val + c * y[t]);
                if (over) break;
            }
            cur[t] = 0;
        };
        rec(0, C, 0.0);
        return !over;
    }

    // exact cover of demands td by `target` patterns from enumPats with total rc <= G
    bool ecShuffle = false;
    vector<int> ecChosen;
    long long ecNodes = 0, ecLimit = 0;
    bool ecAbort = false;
    vector<vector<int>> patsOfType;
    bool ecDfs(vector<int>& d, int binsLeft, double gLeft, ll remSum, double deadline) {
        if (remSum == 0) return binsLeft >= 0;
        if (binsLeft <= 0) return false;
        if ((remSum + C - 1) / C > binsLeft) return false;
        if (++ecNodes > ecLimit || ((ecNodes & 1023) == 0 && (gStop.load() || elapsed() > deadline))) {
            ecAbort = true;
            return false;
        }
        // fail-first: type with remaining demand and fewest fitting patterns
        int bestT = -1, bestCnt = INT_MAX;
        for (int t = 0; t < T; ++t) {
            if (d[t] == 0) continue;
            int c = 0;
            for (int p : patsOfType[t]) {
                if (enumRc[p] > gLeft + 1e-9) continue;
                bool fit = true;
                for (auto& e : enumPats[p]) if (e.second > d[e.first]) { fit = false; break; }
                if (fit && ++c >= bestCnt) break;
            }
            if (c < bestCnt) { bestCnt = c; bestT = t; if (c == 0) return false; }
        }
        // branch over fitting patterns containing bestT (smallest rc first)
        vector<int> cand;
        for (int p : patsOfType[bestT]) {
            if (enumRc[p] > gLeft + 1e-9) continue;
            bool fit = true;
            for (auto& e : enumPats[p]) if (e.second > d[e.first]) { fit = false; break; }
            if (fit) cand.push_back(p);
        }
        if (ecShuffle) shuffle(cand.begin(), cand.end(), rng);
        stable_sort(cand.begin(), cand.end(), [&](int a, int b) { return enumRc[a] < enumRc[b] - 1e-9; });
        for (int p : cand) {
            ll ws = 0;
            for (auto& e : enumPats[p]) { d[e.first] -= e.second; ws += ts[e.first] * e.second; }
            ecChosen.push_back(p);
            if (ecDfs(d, binsLeft - 1, gLeft - enumRc[p], remSum - ws, deadline)) return true;
            ecChosen.pop_back();
            for (auto& e : enumPats[p]) d[e.first] += e.second;
            if (ecAbort) return false;
        }
        return false;
    }

    // returns 1 = solution found (assign filled), 0 = proven none with these duals (target infeasible),
    // -1 = gave up (too many patterns / node limit / time)
    int rcCover(int target, double deadline, vector<int>& assign, size_t cap, long long nodeLimit) {
        if (!rootYValid) return -1;
        const vector<double>& Y = rootY;
        double yd = 0;
        for (int t = 0; t < T; ++t) yd += Y[t] * td[t];
        double G = (double)target - yd;
        if (G < -1e-6) return 0;
        if (G > rcMaxGap) return -1;  // too many candidate patterns to be useful
        G = max(G, 0.0) + 1e-7;
        enumExact = rootFill;
        double t0 = elapsed();
        if (!(enumTarget == target && !enumPats.empty())) {
            double enumDeadline = min(deadline, t0 + max(0.5, 0.05 * (deadline - t0)));
            if (!enumPatterns(Y, G, cap, enumDeadline)) {
                if (verbose) fprintf(stderr, "  rcCover target %d G %.6f gave up after %zu patterns t=%.2f\n", target, G, enumPats.size(), elapsed());
                enumPats.clear(); enumRc.clear();
                return -1;
            }
            enumTarget = target;
        }
        patsOfType.assign(T, {});
        for (size_t p = 0; p < enumPats.size(); ++p)
            for (auto& e : enumPats[p]) patsOfType[e.first].push_back((int)p);
        vector<int> d = td;
        ll remSum = 0;
        for (int t = 0; t < T; ++t) remSum += (ll)td[t] * ts[t];
        ecChosen.clear();
        ecShuffle = rcSlice > 0.31;  // diversify retries
        ecNodes = 0;
        ecLimit = nodeLimit;
        ecAbort = false;
        if (verbose) fprintf(stderr, "  rcCover target %d G %.6f patterns %zu t=%.2f\n", target, G, enumPats.size(), elapsed());
        bool ok = ecDfs(d, target, G, remSum, deadline);
        if (verbose) fprintf(stderr, "  rcCover ok %d nodes %lld abort %d t=%.2f\n", (int)ok, ecNodes, (int)ecAbort, elapsed());
        if (!ok) return ecAbort ? -1 : 0;
        assign.assign(n, -1);
        vector<int> ptr(T, 0);
        int b = 0;
        for (int p : ecChosen) {
            for (auto& e : enumPats[p])
                for (int c = 0; c < e.second; ++c) assign[titems[e.first][ptr[e.first]++]] = b;
            ++b;
        }
        return 1;
    }

    // build a full assignment from a list of patterns (type,count) + leftover items packed by FFD
    int buildSolution(const vector<int>& pats, const vector<int>& dRem0, vector<int>& assign) {
        (void)dRem0;
        assign.assign(n, -1);
        vector<int> ptr(T, 0);
        int nb = 0;
        vector<ll> rem;
        for (int pid : pats) {
            ll l = 0;
            bool any = false;
            for (auto& e : pool[pid])
                for (int c = 0; c < e.second; ++c) {
                    int t = e.first;
                    while (t < T && ptr[t] >= td[t]) ++t;  // substitute a smaller size
                    if (t < T && ptr[t] < td[t]) {
                        assign[titems[t][ptr[t]++]] = nb;
                        l += ts[t];
                        any = true;
                    }
                }
            if (any) { rem.push_back(C - l); nb++; }
        }
        // leftovers: FFD (items in descending order)
        for (int t = 0; t < T; ++t)
            while (ptr[t] < td[t]) {
                int i = titems[t][ptr[t]++];
                int b = -1;
                for (int j = 0; j < nb; ++j)
                    if (rem[j] >= w[i]) { b = j; break; }
                if (b < 0) { b = nb++; rem.push_back(C); }
                rem[b] -= w[i];
                assign[i] = b;
            }
        return nb;
    }

    // ---- LP-guided depth-first search over pattern fixings (limited discrepancy) ----
    int target_ = 0;
    double deadline_ = 0;
    int bestFound_ = INT_MAX;
    vector<int> bestAssign_;
    long long nodes_ = 0, nodeLimit_ = 0;
    bool done_ = false;

    // returns true when a solution with <= target bins was found
    bool lds(vector<int>& d, vector<int>& fixed, int disc) {
        if (done_) return true;
        if (gStop.load() || elapsed() > deadline_ || ++nodes_ > nodeLimit_) { done_ = true; return false; }
        double z;
        vector<pair<int, double>> x;
        stopAbove = earlyMode ? (double)(target_ - (int)fixed.size()) : -1.0;
        {
            // residual is a perfect packing for the target: all remaining bins must be full
            ll rs = 0;
            for (int t = 0; t < T; ++t) rs += (ll)d[t] * ts[t];
            exactFill = exactModeOK && rs == (ll)(target_ - (int)fixed.size()) * C;
        }
        bool isRoot = fixed.empty();
        if (isRoot && rootTarget == target_) {
            z = rootZ; x = rootX; dualBound = rootBound; pricingExact = rootExact; exactFill = rootFill;
        } else {
            if (!solveLP(d, z, x, deadline_)) { done_ = true; return false; }
            if (isRoot) {
                rootTarget = target_; rootZ = z; rootX = x; rootBound = dualBound;
                rootExact = pricingExact; rootFill = exactFill;
                rootY = lastY; rootYValid = lastYValid && earlyStop == 0;
            }
        }
        if (isRoot && rcTried != target_ && rootYValid && rcEnable) {
            // one cover attempt per root visit with a time slice that doubles on every retry
            if (rcLastTarget != target_) { rcLastTarget = target_; rcSlice = 0.3; }
            else rcSlice *= 2;
            vector<int> asg;
            double dl = min(deadline_, elapsed() + rcSlice);
            int res = rcCover(target_, dl, asg, 100000, LLONG_MAX);
            if (res == 0 || (res == -1 && enumPats.empty())) rcTried = target_;  // no point retrying
            if (res == 1) {
                bestFound_ = (int)ecChosen.size();  // a cover may use fewer than target_ patterns
                bestAssign_ = asg;
                done_ = true;
                return true;
            }
        }
        double bnd = pricingExact ? dualBound : z;
        int lpb = (int)ceil(bnd / (1.0 + 1e-8) - 1e-6);
        if (fixed.empty()) {
            lastLP = bnd;
            lastExact = exactFill;
            if (verbose) fprintf(stderr, "  root LP z=%.6f bound=%.6f early=%d t=%.2f\n", z, bnd, earlyStop, elapsed());
        }
        {
            vector<int> pats = fixed, asg;
            for (auto& e : x)
                for (int k = 0; k < (int)floor(e.second + 1e-9); ++k) pats.push_back(e.first);
            int nb = buildSolution(pats, d, asg);
            if (nb < bestFound_) { bestFound_ = nb; bestAssign_ = asg; }
            if (nb <= target_) { done_ = true; return true; }
        }
        if ((int)fixed.size() + lpb > target_ || x.empty()) return false;
        // order candidates: largest value first, random tie-break among near-equal values
        vector<pair<double, int>> cand;
        for (auto& e : x) cand.push_back({e.second + candNoise * (double)(rng() % 1000) / 1000.0, e.first});
        sort(cand.rbegin(), cand.rend());
        // if some columns are >= 1, fix all of those (no branching on this step)
        vector<int> intCols;
        for (auto& e : x)
            if (e.second >= 1.0 - 1e-6)
                for (int k = 0; k < (int)floor(e.second + 1e-6); ++k) intCols.push_back(e.first);
        int branches = intCols.empty() ? min<int>((int)cand.size(), disc + 1) : 1;
        for (int bi = 0; bi < branches; ++bi) {
            vector<int> toFix;
            if (!intCols.empty()) toFix = intCols;
            else toFix.push_back(cand[bi].second);
            size_t fixedBefore = fixed.size();
            vector<int> dSave = d;
            for (int pid : toFix) {
                vector<pair<int, int>> p = fitPattern(pool[pid], d);
                if (p.empty()) continue;
                int q = addCol(p);
                for (auto& e : p) d[e.first] -= e.second;
                fixed.push_back(q);
            }
            bool ok = lds(d, fixed, disc - bi);
            if (ok) return true;
            d = dSave;
            fixed.resize(fixedBefore);
            if (done_) return false;
        }
        return false;
    }

    // search with increasing discrepancy; returns best number of bins found
    int dive(int target, double deadline, vector<int>& bestAssign) {
        target_ = target;
        deadline_ = deadline;
        bestFound_ = INT_MAX;
        for (int disc = 0; disc <= maxDisc; ++disc) {
            vector<int> d = td, fixed;
            nodes_ = 0;
            nodeLimit_ = 200000;
            done_ = false;
            bool ok = lds(d, fixed, disc);
            if (getenv("BPP_VERBOSE")) fprintf(stderr, "  kp %lld calls nodes %lld %.2fs pivots %lld pool %zu\n", kpCalls, kpNodes, kpTime, totPivots, pool.size());
            if (getenv("BPP_VERBOSE")) fprintf(stderr, "  lds disc %d nodes %lld best %d t=%.2f\n", disc, nodes_, bestFound_, elapsed());
            if (ok || gStop.load() || elapsed() > deadline) break;
        }
        bestAssign = bestAssign_;
        return bestFound_;
    }
};
