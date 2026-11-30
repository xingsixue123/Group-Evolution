// MaxCut solver: graph reductions + simulated annealing (+ V-cycles / tabu tail).
//
// Reads an MQLib-format graph on stdin, prints n lines of 0/1 on stdout.
// Each edge line is parsed on its own; lines with a missing number, an
// out-of-range endpoint or a self-loop are ignored (count on stderr), and
// zero weights are dropped.
// 1. Reductions (queue until none applies or MAXCUT_REDCAP (5%) of the budget
//    + 1 s is spent; building the lists first is not capped): degree-0
//    vertices; degree-2 vertices (one edge of weight max(w1,w2)-max(w1+w2,0));
//    degree-3 vertices by Y-Delta (three edges among the neighbours); dominant
//    edges |w_vu| >= sum of v's other |w| (v contracted into u on the same /
//    opposite side; covers degree 1). Value-preserving except that merged
//    weights with |w| <= 1e-12*max|w| are dropped. Removed vertices are placed
//    after solving, in reverse order of removal.
// 2. Simulated annealing on the reduced graph: vertex-order sweeps, Metropolis
//    test against a table of Exp(1) variates, per-vertex temperatures
//    T * sd_v / sd_q (sd_v = sqrt(sum of squared incident weights), sd_q its
//    0.9-quantile = T0), geometric T0 -> T1 = 0.02*mean|w|, random restarts,
//    each anneal ending with a sweep descent. A 500-sweep calibration anneal,
//    then the SA share is split into 3, 2, 1 anneals. Dense graphs (n <= 9000,
//    density >= 0.6) flip along rows of a dense weight matrix.
// 3. Kernels with n >= 2000 and average degree <= 30: the last half of the
//    time after calibration runs multilevel V-cycles from the best cut
//    (matching along the strongest satisfied edge, ~150 vertices at the
//    coarsest level, 50 low-temperature SA sweeps + descent per level).
//    Other kernels with n <= 20000: the last quarter of the time left when
//    the search starts (after parsing, reductions, the DP attempt and the
//    calibration anneal) runs an iterated tabu search (tenure min(20, n/4),
//    rounds of 10000 iterations, Palubeckis MST2 SelectVariables/
//    SteepestAscent perturbation) from the best annealed cut.
//    Kernels whose tail ratio R = T0 / (mean|w| sqrt(avg degree)) is >= 4
//    (heavy-tailed weights) give 60% of that remaining time to the tail.
//    Before any search, an exact max-sum variable elimination (bucket
//    elimination along a greedy min-degree order) is tried on kernels with
//    at most 4M adjacency entries and at most 22*n edges. It runs only if the
//    order's width is <= 22, the tables total <= 3e7 entries, and an
//    estimate of the work (sum over eliminations of 2^(d+1) times the factor
//    sizes in the bucket, at 5e7 evaluations/s) fits in the DP's time cap
//    (15% of the budget from the start of the DP, at most half the time
//    left). The cap is checked every 64 ordering steps and every ~2^20
//    factor evaluations, so it is a soft bound (overshoot well under 1 s in
//    my tests). The DP cut replaces the search if its value matches the
//    recomputed cut. Exceptions (e.g. std::bad_alloc) in the DP make it
//    count as skipped; elsewhere they end the run with the current cut
//    printed rather than no output.
// 4. A descent from the best kernel cut, the lift, and a 1-flip descent on
//    the original graph. The best cut is printed.
// Alternatives kept for experiments: Breakout Local Search (MAXCUT_ALGO=bls),
// the iterated tabu search alone (MAXCUT_ALGO=tabu), consensus rounds
// (MAXCUT_CONSF), a BURER2002 warm start (MAXCUT_BURERF).
// Runs are seed-controlled (MAXCUT_SEED) but not deterministic: anneal
// lengths and phase switches depend on measured wall-clock time.
// Environment (all optional; judging sets none):
//   MAXCUT_SECONDS  wall-clock budget measured from program start (default 535)
//   MAXCUT_SEED     RNG seed (default 1)
//   MAXCUT_ALGO     sa (default) | bls | tabu
//   MAXCUT_SAT0, MAXCUT_SAQ, MAXCUT_SAT1, MAXCUT_SAT1MED, MAXCUT_SANUM,
//   MAXCUT_SACAL, MAXCUT_SAMAX, MAXCUT_SAREHEAT  SA schedule
//   MAXCUT_NOREDUCE, MAXCUT_REDCAP, MAXCUT_NOYDELTA  reductions
//   MAXCUT_MLF, MAXCUT_MLMIN, MAXCUT_MLDEG, MAXCUT_MLS, MAXCUT_MLT  V-cycles
//   MAXCUT_TABUF, MAXCUT_TT, MAXCUT_R1, MAXCUT_R2, MAXCUT_TTR, MAXCUT_SEL  tabu
//   MAXCUT_LOCALT (default 1)  per-vertex temperatures
//   MAXCUT_DDENS, MAXCUT_DMAXN  dense weight-matrix flips
//   MAXCUT_CONSF, MAXCUT_CSS, MAXCUT_CSF  consensus rounds (off)
//   MAXCUT_BURERF  BURER2002 warm start (off)
//   MAXCUT_NODP, MAXCUT_DPW, MAXCUT_DPMEM, MAXCUT_DPCAP, MAXCUT_DPRATE  exact DP
//   MAXCUT_TABUR  tail-ratio threshold for the 60% tabu tail (default 4)
//   MAXCUT_L0F, MAXCUT_LMAXF, MAXCUT_T, MAXCUT_P0, MAXCUT_Q  BLS parameters

#include <algorithm>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <vector>
#include <iostream>
#include <set>
#include <unordered_set>

#include "heuristics/heuristic_factory.h"
#include "heuristics/maxcut/max_cut_simple_solution.h"
#include "problem/max_cut_instance.h"

using namespace std;

static chrono::steady_clock::time_point g_start;
static double elapsed() {
  return chrono::duration<double>(chrono::steady_clock::now() - g_start).count();
}

static double envd(const char* name, double def) {
  const char* e = getenv(name);
  return (e && *e) ? atof(e) : def;
}

struct Rng {
  uint64_t s;
  explicit Rng(uint64_t seed) : s(seed * 0x9E3779B97F4A7C15ULL + 0x1234567ULL) {}
  uint64_t next() {
    s ^= s << 7;
    s ^= s >> 9;
    return s;
  }
  int below(int n) { return (int)((next() >> 11) % (uint64_t)n); }
  double unif() { return (next() >> 11) * (1.0 / 9007199254740992.0); }
};

// ---------------------------------------------------------------- input
struct Graph {
  int n = 0;
  vector<int> off, adj;
  vector<double> w;
};

static bool read_all(string* buf) {
  size_t cap = 1 << 20, len = 0;
  buf->resize(cap);
  while (true) {
    size_t r = fread(&(*buf)[len], 1, cap - len, stdin);
    len += r;
    if (r == 0) break;
    if (len == cap) {
      cap *= 2;
      buf->resize(cap);
    }
  }
  buf->resize(len);
  return true;
}

static bool parse_graph(Graph* g) {
  string buf;
  read_all(&buf);
  buf.push_back('\n');
  buf.push_back('\0');
  char* p = &buf[0];
  char* end = p + buf.size() - 1;
  // skip comment / empty lines and find the header
  auto skip_line = [&](char* q) {
    while (q < end && *q != '\n') ++q;
    return q < end ? q + 1 : end;
  };
  long long n = -1, m = -1;
  while (p < end) {
    char* q = p;
    while (q < end && (*q == ' ' || *q == '\t' || *q == '\r')) ++q;
    if (q >= end) break;
    if (*q == '#' || *q == '\n') {
      p = skip_line(q);
      continue;
    }
    char* e1;
    n = strtoll(q, &e1, 10);
    m = strtoll(e1, &e1, 10);
    p = skip_line(e1);
    break;
  }
  if (n < 0) return false;
  g->n = (int)n;
  vector<int> eu, ev;
  vector<double> ew;
  long long bad_lines = 0;
  if (m > 0) {
    eu.reserve(m);
    ev.reserve(m);
    ew.reserve(m);
  }
  while (p < end) {
    char* q = p;
    while (q < end && (*q == ' ' || *q == '\t' || *q == '\r')) ++q;
    if (q >= end) break;
    if (*q == '#' || *q == '\n') {
      p = skip_line(q);
      continue;
    }
    // parse within this line only: terminate it, so that a short line
    // cannot borrow numbers from the next one
    char* le = q;
    while (le < end && *le != '\n') ++le;
    char saved = *le;
    *le = '\0';
    char *e1, *e2, *e3;
    long u = strtol(q, &e1, 10);
    long v = strtol(e1, &e2, 10);
    double wt = strtod(e2, &e3);
    bool ok = (e1 != q && e2 != e1 && e3 != e2);
    *le = saved;
    p = (le < end) ? le + 1 : end;
    if (!ok) {
      ++bad_lines;  // malformed edge line (outside the input format): ignored
      continue;
    }
    if (u < 1 || v < 1 || u > n || v > n || u == v) {
      ++bad_lines;  // out-of-range endpoint or self-loop: ignored
      continue;
    }
    if (wt == 0.0) continue;  // contributes nothing to any cut
    eu.push_back((int)u - 1);
    ev.push_back((int)v - 1);
    ew.push_back(wt);
  }
  if (bad_lines) fprintf(stderr, "parse: %lld malformed/out-of-range edge lines ignored\n", bad_lines);
  vector<int> deg(n + 1, 0);
  for (size_t i = 0; i < eu.size(); ++i) deg[eu[i]]++, deg[ev[i]]++;
  g->off.assign(n + 1, 0);
  for (int i = 0; i < n; ++i) g->off[i + 1] = g->off[i] + deg[i];
  g->adj.resize(g->off[n]);
  g->w.resize(g->off[n]);
  vector<int> pos(g->off.begin(), g->off.end() - 1);
  for (size_t i = 0; i < eu.size(); ++i) {
    int a = eu[i], b = ev[i];
    g->adj[pos[a]] = b, g->w[pos[a]++] = ew[i];
    g->adj[pos[b]] = a, g->w[pos[b]++] = ew[i];
  }
  return true;
}


// ---------------------------------------------------------------- reduction
// Exact reductions. A degree-2 vertex v with neighbours a,b is replaced by an
// edge (a,b) of weight max(w1,w2) - max(w1+w2,0). A vertex v with a dominant
// edge (v,u), |w_vu| >= sum of v's other |w|, has an optimal cut where (v,u)
// is satisfied, so v is contracted into u (same side if w_vu < 0, opposite if
// w_vu > 0). The removed vertices are placed afterwards (lift), in reverse
// order of removal. Rec: a = -1: isolated; b = -1: follows a (w1 = w_vu);
// otherwise degree 2 with neighbours a, b.
struct Reduction {
  int n0 = 0;
  vector<int> to_new;       // original -> reduced index, or -1 if removed
  vector<int> to_old;       // reduced -> original
  struct Rec { int v, a, b; double w1, w2; int c = -1; double w3 = 0; };  // b = -1: degree 1, a = -1: degree 0
  vector<Rec> recs;
  double constant = 0;

  void lift(vector<char>& x) const {  // x indexed by original vertex
    for (int i = (int)recs.size() - 1; i >= 0; --i) {
      const Rec& r = recs[i];
      if (r.a < 0) { x[r.v] = 0; continue; }
      if (r.c >= 0) {  // degree 3 (Y-Delta): pick the better side for v
        double c0 = (x[r.a] ? r.w1 : 0) + (x[r.b] ? r.w2 : 0) + (x[r.c] ? r.w3 : 0);
        double c1 = (x[r.a] ? 0 : r.w1) + (x[r.b] ? 0 : r.w2) + (x[r.c] ? 0 : r.w3);
        x[r.v] = c1 > c0;
        continue;
      }
      if (r.b < 0) { x[r.v] = r.w1 > 0 ? !x[r.a] : x[r.a]; continue; }
      if (x[r.a] == x[r.b]) x[r.v] = (r.w1 + r.w2 > 0) ? !x[r.a] : x[r.a];
      else x[r.v] = (r.w1 >= r.w2) ? !x[r.a] : !x[r.b];
    }
  }
};

static void reduce_graph(const Graph& g, Graph* rg, Reduction* red,
                         double time_cap) {
  int n = g.n;
  red->n0 = n;
  double maxw = 0;
  for (double w : g.w) maxw = max(maxw, fabs(w));
  const double zero = 1e-12 * maxw;
  // adjacency lists; parallel entries are allowed and merged lazily by clean()
  vector<vector<pair<int, double>>> L(n);
  for (int v = 0; v < n; ++v) {
    L[v].reserve(g.off[v + 1] - g.off[v]);
    for (int k = g.off[v]; k < g.off[v + 1]; ++k) L[v].push_back({g.adj[k], g.w[k]});
  }
  vector<char> dead(n, 0), inq(n, 0);
  vector<int> q;
  q.reserve(n);
  for (int v = n - 1; v >= 0; --v) q.push_back(v), inq[v] = 1;
  // approximate live degree and modifications since the last clean; a hub
  // is re-examined only after a fair share of its list has changed, which
  // keeps the total cleaning work linear in the number of modifications
  vector<int> cnt(n), mods(n, 0);
  for (int v = 0; v < n; ++v) cnt[v] = (int)L[v].size();
  auto push = [&](int u) {
    if (dead[u] || inq[u]) return;
    ++mods[u];
    if (cnt[u] <= 64 || 8 * mods[u] >= cnt[u]) q.push_back(u), inq[u] = 1;
  };
  vector<int> posm(n, -1);
  auto clean = [&](int v) {
    auto& l = L[v];
    vector<pair<int, double>> c;
    c.reserve(l.size());
    for (auto& e : l) {
      if (dead[e.first]) continue;
      int pidx = posm[e.first];
      if (pidx >= 0) c[pidx].second += e.second;
      else posm[e.first] = (int)c.size(), c.push_back(e);
    }
    for (auto& f : c) posm[f.first] = -1;
    size_t j = 0;
    for (size_t i = 0; i < c.size(); ++i)
      if (fabs(c[i].second) > zero) c[j++] = c[i];
    c.resize(j);
    l.swap(c);
  };
  long long steps = 0, removed = 0, removed_at_refill = -1;
  const bool ydelta = envd("MAXCUT_NOYDELTA", 0) == 0;
  while (true) {
    if (q.empty()) {
      // re-examine vertices with pending changes that were deferred; stop
      // once a full re-examination removes nothing
      if (removed == removed_at_refill) break;
      removed_at_refill = removed;
      for (int v = n - 1; v >= 0; --v)
        if (!dead[v] && mods[v] > 0 && !inq[v]) q.push_back(v), inq[v] = 1;
      if (q.empty()) break;
    }
    if ((++steps & 255) == 0 && elapsed() > time_cap) break;
    int v = q.back();
    q.pop_back();
    inq[v] = 0;
    if (dead[v]) continue;
    clean(v);
    auto& l = L[v];
    cnt[v] = (int)l.size();
    mods[v] = 0;
    // neighbours lose v if it is removed below
    auto drop_from_neighbours = [&]() {
      for (auto& e : l) cnt[e.first]--;
    };
    if (l.empty()) {
      ++removed;
      dead[v] = 1;
      red->recs.push_back({v, -1, -1, 0, 0});
      continue;
    }
    if (l.size() == 2) {
      int a = l[0].first, b = l[1].first;
      double w1 = l[0].second, w2 = l[1].second;
      double S = max(w1 + w2, 0.0), D = max(w1, w2);
      dead[v] = 1;
      ++removed;
      red->constant += S;
      red->recs.push_back({v, a, b, w1, w2});
      double w = D - S;
      drop_from_neighbours();
      if (fabs(w) > zero) L[a].push_back({b, w}), L[b].push_back({a, w}), cnt[a]++, cnt[b]++;
      push(a), push(b);
      continue;
    }
    if (l.size() == 3 && ydelta) {
      // Y-Delta: v's best contribution depends only on which of a,b,c (if
      // any) is separated from the other two; that function is exactly a
      // constant plus three edges among a, b, c
      int a = l[0].first, b = l[1].first, c = l[2].first;
      double w1 = l[0].second, w2 = l[1].second, w3 = l[2].second;
      double f0 = max(0.0, w1 + w2 + w3);
      double A = max(w1, w2 + w3) - f0, Bv = max(w2, w1 + w3) - f0, C = max(w3, w1 + w2) - f0;
      double yab = 0.5 * (A + Bv - C), yac = 0.5 * (A + C - Bv), ybc = 0.5 * (Bv + C - A);
      dead[v] = 1;
      ++removed;
      red->constant += f0;
      Reduction::Rec r{v, a, b, w1, w2};
      r.c = c, r.w3 = w3;
      red->recs.push_back(r);
      drop_from_neighbours();
      auto addw = [&](int p1, int p2, double w) {
        if (fabs(w) > zero) L[p1].push_back({p2, w}), L[p2].push_back({p1, w}), cnt[p1]++, cnt[p2]++;
      };
      addw(a, b, yab), addw(a, c, yac), addw(b, c, ybc);
      push(a), push(b), push(c);
      continue;
    }
    // dominant edge (includes degree 1): |w_vu| >= sum of the other |w|
    int bi = 0;
    double tot = 0;
    for (size_t i = 0; i < l.size(); ++i) {
      tot += fabs(l[i].second);
      if (fabs(l[i].second) > fabs(l[bi].second)) bi = (int)i;
    }
    double wd = l[bi].second;
    if (fabs(wd) >= tot - fabs(wd) - zero) {
      // contract v into u: same side if wd < 0, opposite side if wd > 0
      int u = l[bi].first;
      dead[v] = 1;
      ++removed;
      red->recs.push_back({v, u, -1, wd, 0});
      if (wd > 0) red->constant += wd;
      drop_from_neighbours();
      for (size_t i = 0; i < l.size(); ++i) {
        if ((int)i == bi) continue;
        int t = l[i].first;
        double w = l[i].second;
        if (wd > 0) red->constant += w, w = -w;
        L[u].push_back({t, w});
        L[t].push_back({u, w});
        cnt[u]++, cnt[t]++;
        push(t);
      }
      push(u);
      vector<pair<int, double>>().swap(L[v]);
    }
  }
  red->to_new.assign(n, -1);
  red->to_old.clear();
  for (int v = 0; v < n; ++v)
    if (!dead[v]) red->to_new[v] = (int)red->to_old.size(), red->to_old.push_back(v);
  int nn = (int)red->to_old.size();
  rg->n = nn;
  rg->off.assign(nn + 1, 0);
  rg->adj.clear();
  rg->w.clear();
  for (int i = 0; i < nn; ++i) {
    int v = red->to_old[i];
    clean(v);
    for (auto& e : L[v]) rg->adj.push_back(red->to_new[e.first]), rg->w.push_back(e.second);
    rg->off[i + 1] = (int)rg->adj.size();
  }
}


// ---------------------------------------------------------------- multilevel
// One coarsening step relative to a cut x: vertices are matched in random
// order with the neighbour of the strongest edge that x satisfies; a pair
// becomes one coarse vertex whose members keep their relative sides
// (flipo[v] = 1 if v is on the other side than its cluster). The coarse cut
// of the induced coarse x equals the fine cut minus a constant.
// Coarse graph for a clustering: cmap[v] = cluster (0..nc-1), flipo[v] = 1 if
// v sits on the other side than its cluster. Parallel edges are merged and
// edges inside a cluster dropped (they only add a constant).
static void build_coarse(const Graph& g, const vector<int>& cmapv,
                         const vector<char>& flipov, int nc, Graph* cg) {
  int n = g.n;
  const vector<int>* cmap = &cmapv;
  const vector<char>* flipo = &flipov;
  // members of each coarse vertex
  vector<int> mstart(nc + 1, 0), mem(n);
  for (int v = 0; v < n; ++v) mstart[(*cmap)[v] + 1]++;
  for (int c = 0; c < nc; ++c) mstart[c + 1] += mstart[c];
  {
    vector<int> pos(mstart.begin(), mstart.end() - 1);
    for (int v = 0; v < n; ++v) mem[pos[(*cmap)[v]]++] = v;
  }
  cg->n = nc;
  cg->off.assign(nc + 1, 0);
  cg->adj.clear();
  cg->w.clear();
  cg->adj.reserve(g.adj.size());
  cg->w.reserve(g.adj.size());
  vector<int> slot(nc, -1);
  for (int c = 0; c < nc; ++c) {
    size_t base = cg->adj.size();
    for (int i = mstart[c]; i < mstart[c + 1]; ++i) {
      int a = mem[i];
      for (int k = g.off[a]; k < g.off[a + 1]; ++k) {
        int b = g.adj[k], cb = (*cmap)[b];
        if (cb == c) continue;
        double w = ((*flipo)[a] != (*flipo)[b]) ? -g.w[k] : g.w[k];
        if (slot[cb] < 0) slot[cb] = (int)cg->adj.size(), cg->adj.push_back(cb), cg->w.push_back(w);
        else cg->w[slot[cb]] += w;
      }
    }
    for (size_t j = base; j < cg->adj.size(); ++j) slot[cg->adj[j]] = -1;
    // drop cancelled edges
    size_t o = base;
    for (size_t j = base; j < cg->adj.size(); ++j)
      if (cg->w[j] != 0.0) cg->adj[o] = cg->adj[j], cg->w[o] = cg->w[j], ++o;
    cg->adj.resize(o);
    cg->w.resize(o);
    cg->off[c + 1] = (int)o;
  }
}

static void coarsen(const Graph& g, const vector<char>& x, Rng& rng, Graph* cg,
                    vector<int>* cmap, vector<char>* flipo, vector<char>* cx) {
  int n = g.n;
  vector<int> order(n);
  for (int i = 0; i < n; ++i) order[i] = i;
  for (int i = n - 1; i > 0; --i) swap(order[i], order[rng.below(i + 1)]);
  vector<int> mate(n, -1);
  for (int v : order) {
    if (mate[v] >= 0) continue;
    int best = -1;
    double bs = 0;
    for (int k = g.off[v]; k < g.off[v + 1]; ++k) {
      int u = g.adj[k];
      if (u == v || mate[u] >= 0) continue;
      double sc = (x[u] != x[v]) ? g.w[k] : -g.w[k];  // > 0: satisfied
      if (sc > bs) bs = sc, best = u;
    }
    if (best >= 0) mate[v] = best, mate[best] = v;
    else mate[v] = v;
  }
  cmap->assign(n, -1);
  flipo->assign(n, 0);
  cx->clear();
  int nc = 0;
  for (int v = 0; v < n; ++v) {
    if ((*cmap)[v] >= 0) continue;
    int u = mate[v];
    (*cmap)[v] = nc;
    cx->push_back(x[v]);
    if (u != v) (*cmap)[u] = nc, (*flipo)[u] = (x[u] != x[v]);
    ++nc;
  }
  build_coarse(g, *cmap, *flipo, nc, cg);
}

// ---------------------------------------------------------------- search
// Max structure over keys: either a tournament tree (sparse graphs) or a
// plain scan (dense graphs, where each flip already costs O(n)).
struct MaxTree {
  int n, P;
  vector<int> t;          // t[i] = argmax index of subtree
  const double* key;
  void init(int n_, const double* k) {
    n = n_;
    key = k;
    P = 1;
    while (P < n) P <<= 1;
    t.assign(2 * P, -1);
    for (int i = 0; i < n; ++i) t[P + i] = i;
    for (int i = P - 1; i >= 1; --i) t[i] = better(t[2 * i], t[2 * i + 1]);
  }
  inline int better(int a, int b) const {
    if (a < 0) return b;
    if (b < 0) return a;
    return key[a] >= key[b] ? a : b;
  }
  inline void update(int v) {
    int i = (P + v) >> 1;
    while (i >= 1) {
      int nb = better(t[2 * i], t[2 * i + 1]);
      if (t[i] == nb && nb != v) break;  // unchanged and v not involved
      t[i] = nb;
      i >>= 1;
    }
  }
  inline int top() const { return t[1]; }
};

struct Solver {
  const Graph& g;
  int n;
  bool use_tree;
  Rng rng;
  double eps;
  vector<char> x;
  vector<double> gain;     // cut change if v is flipped
  vector<double> sgn;      // +1 / -1 copy of x
  vector<double> key;      // gain or -inf (masked, for tabu in perturbation)
  MaxTree tree;
  double cut = 0;
  vector<char> best_x;
  double best_cut = -1e300;
  double deadline;
  long long flips = 0;
  vector<long long> last_move;  // iteration of last move (for recency)
  bool timeout = false;

  Solver(const Graph& gr, uint64_t seed, double dl)
      : g(gr), n(gr.n), rng(seed), deadline(dl) {
    double maxw = 0;
    for (double v : g.w) maxw = max(maxw, fabs(v));
    eps = 1e-9 * max(maxw, 1e-300);
    double avgdeg = n ? (double)g.adj.size() / n : 0;
    use_tree = avgdeg * log2(max(n, 2)) < n;
    x.assign(n, 0);
    gain.assign(n, 0);
    key.assign(n, 0);
    last_move.assign(n, 0);
    // dense weight matrix for fast SA flips on dense graphs
    double dens = n > 1 ? (double)g.adj.size() / ((double)n * (n - 1)) : 0;
    if (n >= 64 && n <= (int)envd("MAXCUT_DMAXN", 9000) && dens >= envd("MAXCUT_DDENS", 0.6)) {
      dmat.assign((size_t)n * n, 0.0);
      for (int v2 = 0; v2 < n; ++v2)
        for (int k = g.off[v2]; k < g.off[v2 + 1]; ++k)
          if (g.adj[k] != v2) dmat[(size_t)v2 * n + g.adj[k]] += g.w[k];
    }
  }
  vector<double> dmat;

  vector<char> init_x;  // optional warm start
  void init_random() {
    if ((int)init_x.size() == n) x = init_x;
    else for (int i = 0; i < n; ++i) x[i] = rng.below(2);
    recompute();
  }

  void recompute() {
    sgn.resize(n);
    for (int i = 0; i < n; ++i) sgn[i] = x[i] ? 1.0 : -1.0;
    cut = 0;
    for (int v = 0; v < n; ++v) {
      double s = 0;
      for (int k = g.off[v]; k < g.off[v + 1]; ++k) {
        int u = g.adj[k];
        if (x[u] == x[v]) s += g.w[k];
        else s -= g.w[k], cut += (u > v ? g.w[k] : 0);
      }
      gain[v] = s;
      key[v] = s;
    }
    if (use_tree) tree.init(n, key.data());
  }

  inline void flip(int v) {
    cut += gain[v];
    gain[v] = -gain[v];
    if (key[v] > -1e299) key[v] = gain[v];
    char xv = x[v] ^ 1;
    x[v] = xv;
    sgn[v] = xv ? 1.0 : -1.0;
    const int* a = g.adj.data();
    const double* w = g.w.data();
    for (int k = g.off[v], e = g.off[v + 1]; k < e; ++k) {
      int u = a[k];
      double d = (x[u] == xv) ? 2 * w[k] : -2 * w[k];
      gain[u] += d;
      if (key[u] > -1e299) {
        key[u] = gain[u];
        if (use_tree) tree.update(u);
      }
    }
    if (use_tree) tree.update(v);
    last_move[v] = ++flips;
  }

  // flip without best-move bookkeeping (SA); key[] is resynced afterwards
  inline void flip_fast(int v) {
    cut += gain[v];
    gain[v] = -gain[v];
    x[v] ^= 1;
    double* sg = sgn.data();
    sg[v] = -sg[v];
    const double c = 2 * sg[v];
    double* gn = gain.data();
    if (!dmat.empty()) {
      // dense mode: contiguous row of the weight matrix (W[v][v] = 0)
      const double* row = dmat.data() + (size_t)v * n;
      for (int u = 0; u < n; ++u) gn[u] += c * row[u] * sg[u];
      return;
    }
    const int* a = g.adj.data();
    const double* w = g.w.data();
    for (int k = g.off[v], e = g.off[v + 1]; k < e; ++k) {
      int u = a[k];
      gn[u] += c * w[k] * sg[u];
    }
  }

  inline int argmax_key() {
    if (use_tree) return tree.top();
    int b = -1;
    double bv = -1e300;
    const double* k = key.data();
    for (int i = 0; i < n; ++i)
      if (k[i] > bv) bv = k[i], b = i;
    return b;
  }

  inline void mask(int v) {
    key[v] = -1e300;
    if (use_tree) tree.update(v);
  }
  inline void unmask(int v) {
    key[v] = gain[v];
    if (use_tree) tree.update(v);
  }

  void save_best() {
    if (cut > best_cut + eps) {
      best_cut = cut;
      best_x = x;
    }
  }

  bool check_time() {
    if ((flips & 1023) == 0 && elapsed() > deadline) timeout = true;
    return timeout;
  }

  // steepest descent to a local optimum
  void descent() {
    while (true) {
      int v = argmax_key();
      if (v < 0 || gain[v] <= eps) break;
      flip(v);
      if (check_time()) break;
    }
  }

  // Palubeckis MST2-style perturbation: pick nsel variables by gain-biased
  // roulette (simulating flips for the gains), then greedily re-decide them.
  void select_and_ascent(int nsel) {
    const double lambda = 5000.0;
    nsel = min(nsel, n);
    vector<double> d(gain);
    vector<char> chosen(n, 0);
    vector<int> I;
    I.reserve(nsel);
    vector<double> e(n);
    for (int c = 0; c < nsel; ++c) {
      double dmin = 1e300, dmax = -1e300;
      for (int i = 0; i < n; ++i)
        if (!chosen[i]) dmin = min(dmin, d[i]), dmax = max(dmax, d[i]);
      double tot = 0;
      for (int i = 0; i < n; ++i) {
        double ev = 0;
        if (!chosen[i]) {
          if (dmax - dmin < 1e-6) ev = 1.0;
          else if (d[i] <= 0 && dmin < 0) ev = 1.0 - d[i] / dmin;
          else if (d[i] == 0 && dmin == 0) ev = 0.0;
          else ev = 1.0 + lambda * d[i] / dmax;
        }
        e[i] = ev;
        tot += ev;
      }
      double r = rng.unif() * tot;
      int k = -1;
      for (int i = 0; i < n; ++i) {
        if (chosen[i]) continue;
        k = i;
        r -= e[i];
        if (r <= 0) break;
      }
      if (k < 0) break;
      chosen[k] = 1;
      I.push_back(k);
      for (int q = g.off[k]; q < g.off[k + 1]; ++q) {
        int u = g.adj[q];
        d[u] += (x[u] == x[k]) ? -2 * g.w[q] : 2 * g.w[q];
      }
    }
    // steepest ascent on I
    vector<char> inI(n, 0);
    for (int i : I) inI[i] = 1;
    vector<double> h1(n, 0), h2(n, 0);
    for (int i : I) {
      h1[i] = gain[i];
      for (int q = g.off[i]; q < g.off[i + 1]; ++q) {
        int u = g.adj[q];
        if (inI[u]) h2[i] += (x[i] == x[u]) ? -2 * g.w[q] : 2 * g.w[q];
      }
    }
    vector<int> to_flip;
    for (size_t it = 0; it < I.size(); ++it) {
      double V1 = -1e300, V2 = -1e300;
      int j = -1, v = -1;
      for (int i : I) {
        if (!inI[i]) continue;
        double q1 = 2 * h1[i] + h2[i], q2 = h1[i];
        int r;
        if (q1 > 0 || (q1 == 0 && q2 >= 0)) r = 1;
        else r = 0, q1 = -q1, q2 = -q2;
        if (q1 > V1 || (q1 == V1 && q2 > V2)) V1 = q1, V2 = q2, j = i, v = r;
      }
      if (j < 0) break;
      if (v == 1) to_flip.push_back(j);
      inI[j] = 0;
      for (int q = g.off[j]; q < g.off[j + 1]; ++q) {
        int u = g.adj[q];
        if (!inI[u]) continue;
        double c = -g.w[q];  // QUBO coefficient
        if (x[j] == x[u]) {
          h2[u] -= 2 * c;
          if (v == 1) h1[u] += 2 * c;
        } else {
          h2[u] += 2 * c;
          if (v == 1) h1[u] -= 2 * c;
        }
      }
    }
    for (int j : to_flip) flip(j);
  }

  // Tabu search for `iters` iterations from the current solution.
  vector<long long> tabu_until;
  long long titer = 0;
  void tabu_round(long long iters, int tbase, int ttr) {
    if ((int)tabu_until.size() != n) tabu_until.assign(n, 0);
    long long stop = titer + iters;
    const double* gn = gain.data();
    while (titer < stop && !timeout) {
      ++titer;
      double thr = best_cut + eps - cut;  // aspiration threshold on gain
      int b = -1, ties = 0;
      double bv = -1e300;
      const long long* tu = tabu_until.data();
      for (int i = 0; i < n; ++i) {
        double gi = gn[i];
        if (gi < bv) continue;
        if (tu[i] > titer && gi <= thr) continue;
        if (gi > bv) {
          bv = gi, b = i, ties = 1;
        } else if (rng.below(++ties) == 0) {
          b = i;
        }
      }
      if (b < 0) continue;
      flip(b);
      tabu_until[b] = titer + tbase + (ttr ? rng.below(ttr + 1) : 0);
      if (cut > best_cut + eps) save_best();
      check_time();
    }
  }

  // Dense graphs: MST2-like iterated tabu search.
  void run_tabu() {
    int tbase = (int)envd("MAXCUT_TT", min(20, max(1, n / 4)));
    int ttr = (int)envd("MAXCUT_TTR", 0);
    long long r1 = (long long)envd("MAXCUT_R1", n > 500 ? 25000 : 10000);
    long long r2 = (long long)envd("MAXCUT_R2", n > 500 ? 10000 : 2500);
    double self = envd("MAXCUT_SEL", 0.4);
    init_random();
    save_best();
    tabu_round(r1, tbase, ttr);
    while (!timeout && elapsed() < deadline) {
      select_and_ascent(max(10, (int)(self * n)));
      for (auto& t : tabu_until) t = 0;
      tabu_round(r2, tbase, ttr);
    }
  }


  // Simulated annealing with sweeps in vertex order; geometric schedule from
  // T0 to T1. A short calibration anneal measures the sweep rate; the rest of
  // the budget is split into `nanneal` equally long anneals.
  int anneals = 0;
  vector<double> expt;
  vector<double> tscale;  // per-vertex temperature factor (local temperatures)
  // first-improvement descent by sweeps (no best-move structure needed)
  void descent_sweep() {
    bool any = true;
    while (any && !timeout) {
      any = false;
      for (int v = 0; v < n; ++v)
        if (gain[v] > eps) flip_fast(v), any = true;
      if (elapsed() > deadline) timeout = true;
    }
  }

  void sa_sweeps(long long S, double T0, double T1) {
    if (expt.empty()) {
      expt.resize(1 << 16);
      for (auto& e : expt) e = -log(1.0 - rng.unif());
    }
    const double* et = expt.data();
    double fac = pow(T1 / T0, 1.0 / max(1LL, S - 1));
    double T = T0;
    for (long long sw = 0; sw < S && !timeout; ++sw, T *= fac) {
      for (int v = 0; v < n; ++v) {
        double gv = gain[v];
        if (gv > 0 || -gv < T * et[rng.next() >> 48]) flip_fast(v);
      }
      if ((sw & 7) == 0 && elapsed() > deadline) timeout = true;
    }
  }

  // low-temperature SA from the cut xin, then descent; keeps xin if worse
  void refine_from(const vector<char>& xin, long long S, double Ts, double Te) {
    x = xin;
    recompute();
    double c0 = cut;
    sa_sweeps(S, Ts, Te);
    descent_sweep();
    if (cut < c0 - eps) {
      x = xin;
      recompute();
    }
  }

  // level temperatures: T0 = quantile of per-vertex gain std, T1 = 0.02 mean|w|
  void temps(double* T0, double* T1) {
    double avgw = 0;
    for (double v : g.w) avgw += fabs(v);
    avgw /= max<size_t>(1, g.w.size());
    vector<double> sd(n);
    for (int v = 0; v < n; ++v) {
      double s2 = 0;
      for (int k = g.off[v]; k < g.off[v + 1]; ++k) s2 += g.w[k] * g.w[k];
      sd[v] = sqrt(s2);
    }
    int idx = min(n - 1, (int)(0.9 * n));
    nth_element(sd.begin(), sd.begin() + idx, sd.end());
    *T0 = max(sd[idx], 1e-12);
    *T1 = 0.02 * max(avgw, 1e-300);
  }


  // One V-cycle from the best cut: coarsen relative to it down to a few
  // hundred vertices, then refine every level (coarsest first) with a short
  // low-temperature SA plus descent, projecting the cut down level by level.
  void vcycle(long long S, double tfrac) {
    vector<Graph> gs;
    gs.reserve(64);
    vector<vector<int>> cms;
    vector<vector<char>> fos, xs;
    const Graph* cur = &g;
    vector<char> cx = best_x;
    while (cur->n > 150 && gs.size() < 60) {
      if (elapsed() > deadline) {
        timeout = true;
        return;
      }
      Graph cg;
      vector<int> cm;
      vector<char> fo, nx;
      coarsen(*cur, cx, rng, &cg, &cm, &fo, &nx);
      if (cg.n > 0.9 * cur->n) break;
      cms.push_back(std::move(cm));
      fos.push_back(std::move(fo));
      xs.push_back(cx);
      gs.push_back(std::move(cg));
      cur = &gs.back();
      cx.swap(nx);
    }
    for (int l = (int)gs.size() - 1; l >= 0 && !timeout; --l) {
      Solver s(gs[l], rng.next(), deadline);
      double a0, a1;
      s.temps(&a0, &a1);
      s.refine_from(cx, S, tfrac * a0, a1);
      if (s.timeout) timeout = true;
      // project to the finer level
      const vector<char>& sx = s.x;
      vector<char> fx(cms[l].size());
      for (size_t v = 0; v < fx.size(); ++v) fx[v] = sx[cms[l][v]] ^ fos[l][v];
      cx.swap(fx);
    }
    if (timeout) return;
    double a0, a1;
    temps(&a0, &a1);
    refine_from(cx, S, tfrac * a0, a1);
    save_best();
  }


  // ---- elite pool and consensus contraction
  vector<pair<double, vector<char>>> elites;
  int elite_k = 4;
  void add_elite(const vector<char>& xs, double c) {
    vector<char> y = xs;
    if (n && y[0])
      for (auto& b : y) b ^= 1;  // x and its complement are the same cut
    for (auto& e : elites)
      if (e.second == y) return;
    elites.push_back({c, std::move(y)});
    sort(elites.begin(), elites.end(),
         [](const pair<double, vector<char>>& a, const pair<double, vector<char>>& b) {
           return a.first > b.first;
         });
    if ((int)elites.size() > elite_k) elites.pop_back();
  }

  // Contract every edge whose relative sides agree in all elite cuts, anneal
  // the coarse graph from random cuts, project the best back and refine it.
  // Returns the coarse size (0 if not run).
  int consensus_round(long long Sc, long long Sf) {
    if (elites.size() < 2) return 0;
    vector<int> par(n);
    vector<char> pty(n, 0);  // parity to parent
    for (int i = 0; i < n; ++i) par[i] = i;
    auto find = [&](int v, char* p) {
      char acc = 0;
      int r = v;
      while (par[r] != r) acc ^= pty[r], r = par[r];
      // path compression
      char a2 = acc;
      while (par[v] != v) {
        int nx = par[v];
        char pv = pty[v];
        par[v] = r, pty[v] = a2;
        a2 ^= pv;
        v = nx;
      }
      *p = acc;
      return r;
    };
    const vector<char>& e0 = elites[0].second;
    for (int u = 0; u < n; ++u) {
      for (int k = g.off[u]; k < g.off[u + 1]; ++k) {
        int v = g.adj[k];
        if (v <= u) continue;
        char p0 = e0[u] ^ e0[v];
        bool agree = true;
        for (size_t j = 1; j < elites.size() && agree; ++j)
          agree = ((elites[j].second[u] ^ elites[j].second[v]) == p0);
        if (!agree) continue;
        char pu, pv;
        int ru = find(u, &pu), rv = find(v, &pv);
        if (ru == rv) continue;
        par[ru] = rv, pty[ru] = pu ^ pv ^ p0;
      }
    }
    vector<int> cmap(n, -1), rootid(n, -1);
    vector<char> flipo(n, 0);
    int nc = 0;
    for (int v = 0; v < n; ++v) {
      char p;
      int r = find(v, &p);
      if (rootid[r] < 0) rootid[r] = nc++;
      cmap[v] = rootid[r];
      flipo[v] = p;
    }
    if (nc < 2) return 0;
    Graph cg;
    build_coarse(g, cmap, flipo, nc, &cg);
    Solver cs(cg, rng.next(), deadline);
    cs.use_tree = false;
    double a0, a1;
    cs.temps(&a0, &a1);
    cs.anneal(Sc, a0, a1);
    if (cs.timeout) timeout = true;
    vector<char> fx(n);
    for (int v = 0; v < n; ++v) fx[v] = cs.best_x[cmap[v]] ^ flipo[v];
    double t0, t1;
    temps(&t0, &t1);
    refine_from(fx, Sf, 0.1 * t0, t1);
    save_best();
    add_elite(x, cut);
    return nc;
  }

  void anneal(long long S, double T0, double T1, bool from_best = false) {
    if (from_best && (int)best_x.size() == n) x = best_x;
    else for (int i = 0; i < n; ++i) x[i] = rng.below(2);
    recompute();
    double fac = pow(T1 / T0, 1.0 / max(1LL, S - 1));
    double T = T0;
    // table of exponential variates: accept a worsening move iff
    // -gain < T * E with E ~ Exp(1)  (equivalent to u < exp(gain/T))
    if (expt.empty()) {
      expt.resize(1 << 16);
      for (auto& e : expt) e = -log(1.0 - rng.unif());
    }
    const double* et = expt.data();
    if ((int)tscale.size() != n) tscale.assign(n, 1.0);
    const double* ts = tscale.data();
    for (long long sw = 0; sw < S && !timeout; ++sw, T *= fac) {
      for (int v = 0; v < n; ++v) {
        double gv = gain[v];
        if (gv > 0 || -gv < T * ts[v] * et[rng.next() >> 48]) flip_fast(v);
      }
      if (cut > best_cut + eps) save_best();
      if ((sw & 7) == 0 && elapsed() > deadline) timeout = true;
    }
    if (!timeout) descent_sweep();
    for (int i = 0; i < n; ++i) key[i] = gain[i];
    save_best();
    if (!timeout) add_elite(x, cut);
    ++anneals;
  }

  void run_sa() {
    use_tree = false;  // SA needs no best-move structure
    double avgw = 0;
    for (double v : g.w) avgw += fabs(v);
    avgw /= max<size_t>(1, g.w.size());
    double avgdeg = (double)g.adj.size() / n;
    // T0 from the spread of flip gains under a random cut: gain_v has std
    // sqrt(sum_e w_e^2); take a high quantile over vertices so that hubs
    // and heavy vertices still move early in the anneal.
    double T0;
    double q = envd("MAXCUT_SAQ", 0.9);
    if (q < 0) {
      T0 = envd("MAXCUT_SAT0", 1.0) * avgw * sqrt(max(1.0, avgdeg));
    } else {
      vector<double> sd(n);
      for (int v = 0; v < n; ++v) {
        double s2 = 0;
        for (int k = g.off[v]; k < g.off[v + 1]; ++k) s2 += g.w[k] * g.w[k];
        sd[v] = sqrt(s2);
      }
      vector<double> sd0(sd);
      int idx = min(n - 1, (int)(q * n));
      nth_element(sd.begin(), sd.begin() + idx, sd.end());
      T0 = envd("MAXCUT_SAT0", 1.0) * max(sd[idx], 1e-12);
      if (envd("MAXCUT_LOCALT", 1) > 0) {
        // local temperatures: vertex v anneals at T * sd_v / sd_q
        tscale.resize(n);
        for (int v = 0; v < n; ++v) tscale[v] = max(sd0[v], 1e-12) / max(sd[idx], 1e-12);
      }
    }
    double T1 = envd("MAXCUT_SAT1", 0.02) * avgw;
    if (envd("MAXCUT_SAT1MED", 0) > 0) {
      // end temperature from the median |w| (heavy-tailed weights)
      vector<double> aw(g.w.size());
      for (size_t i = 0; i < aw.size(); ++i) aw[i] = fabs(g.w[i]);
      nth_element(aw.begin(), aw.begin() + aw.size() / 2, aw.end());
      T1 = envd("MAXCUT_SAT1", 0.02) * max(aw[aw.size() / 2], 1e-300);
    }
    int nanneal = max(1, (int)envd("MAXCUT_SANUM", 3));
    long long S0 = (long long)envd("MAXCUT_SACAL", 500);
    long long smax = (long long)envd("MAXCUT_SAMAX", 1e15);  // cap on anneal length (sweeps)
    double reheat = envd("MAXCUT_SAREHEAT", 0);  // >0: later anneals restart from best at T0*reheat
    // optional tabu tail: the last fraction of the budget runs the
    // MST2-like iterated tabu search from the best annealed cut
    // multilevel V-cycles on large sparse graphs: the last mlf of the budget
    double mlf = envd("MAXCUT_MLF", 0.5);
    if (n < (int)envd("MAXCUT_MLMIN", 2000) || avgdeg > envd("MAXCUT_MLDEG", 30)) mlf = 0;
    // graphs without V-cycles: the last quarter runs the tabu tail
    // heavy-tailed kernels (R = T0 / (mean|w| sqrt(avg degree)) large) get a
    // longer tabu tail: one-flip tabu search copes better with weight scales
    // spread over orders of magnitude than a single annealing schedule
    double R = T0 / max(avgw * sqrt(max(1.0, avgdeg)), 1e-300);
    double tabuf = envd("MAXCUT_TABUF", mlf > 0 ? 0.0 : (R >= envd("MAXCUT_TABUR", 4.0) ? 0.6 : 0.25));
    fprintf(stderr, "R %.2f mlf %.2f tabuf %.2f\n", R, mlf, tabuf);
    if (n > 20000) tabuf = 0;
    double final_deadline = deadline;
    deadline = elapsed() + (deadline - elapsed()) * (1 - tabuf);
    double t0 = elapsed();
    anneal(S0, T0, T1);
    double per = (elapsed() - t0) / S0;
    double consf = envd("MAXCUT_CONSF", 0.0);
    if (mlf > 0) consf = 0;
    double sa_deadline = deadline;
    if (mlf > 0) deadline = elapsed() + (deadline - elapsed()) * (1 - mlf);
    if (consf > 0) deadline = elapsed() + (deadline - elapsed()) * (1 - consf);
    while (!timeout && elapsed() < deadline) {
      double rem = deadline - elapsed();
      int k = nanneal;
      long long S = (long long)(rem / k / max(per, 1e-9) * 0.97);
      if (S > smax) S = smax;
      if (S < S0) S = S0;
      double ts = elapsed();
      if (reheat > 0 && anneals >= 2) anneal(S, T0 * reheat, T1, true);
      else anneal(S, T0, T1);
      if (!timeout) per = (elapsed() - ts) / S;
      if (nanneal > 1) --nanneal;
    }
    fprintf(stderr, "sa: anneals %d sweep %.3gs T0 %.3g T1 %.3g best %.6f\n", anneals, per, T0, T1, best_cut);
    if (consf > 0) {
      deadline = sa_deadline;
      timeout = false;
      long long Sc = (long long)envd("MAXCUT_CSS", 2000);
      long long Sf = (long long)envd("MAXCUT_CSF", 20);
      int rounds = 0, small = 0;
      double last_best = best_cut;
      while (!timeout && elapsed() < deadline) {
        int nc = consensus_round(Sc, Sf);
        ++rounds;
        if (best_cut > last_best + eps) last_best = best_cut, small = 0;
        else ++small;
        // stagnation: add diversity with a fresh anneal of the measured length
        if (nc == 0 || small >= 5) {
          double rem = deadline - elapsed();
          long long S = (long long)min(rem / max(per, 1e-9) * 0.97, 0.25 * (sa_deadline - t0) / max(per, 1e-9));
          if (S >= S0) anneal(S, T0, T1);
          small = 0;
        }
      }
      fprintf(stderr, "cons: rounds %d best %.6f\n", rounds, best_cut);
    }
    if (mlf > 0) {
      deadline = sa_deadline;
      timeout = false;
      long long S = (long long)envd("MAXCUT_MLS", 50);
      double tf = envd("MAXCUT_MLT", 0.3);
      int cyc = 0;
      while (!timeout && elapsed() < deadline) vcycle(S, tf), ++cyc;
      fprintf(stderr, "ml: cycles %d best %.6f\n", cyc, best_cut);
    }
    // the best cut may have been recorded mid-anneal: make it 1-flip optimal
    if ((int)best_x.size() == n) {
      x = best_x;
      recompute();
      timeout = false;
      deadline += 1.0;
      descent_sweep();
      save_best();
    }
    deadline = final_deadline;
    if (tabuf > 0 && elapsed() < deadline) {
      timeout = false;
      x = best_x;
      recompute();
      int tbase = (int)envd("MAXCUT_TT", min(20, max(1, n / 4)));
      long long r2 = (long long)envd("MAXCUT_R2", n > 500 ? 10000 : 2500);
      for (auto& t : tabu_until) t = 0;
      tabu_round(r2, tbase, 0);
      while (!timeout && elapsed() < deadline) {
        select_and_ascent(max(10, (int)(0.4 * n)));
        for (auto& t : tabu_until) t = 0;
        tabu_round(r2, tbase, 0);
      }
    }
  }

  void run() {
    const char* algo = getenv("MAXCUT_ALGO");
    string a = algo ? algo : "sa";
    if (a == "sa") { run_sa(); return; }
    if (a == "tabu" || (!use_tree && a != "bls")) {
      run_tabu();
      return;
    }
    double L0f = envd("MAXCUT_L0F", 0.01), Lmaxf = envd("MAXCUT_LMAXF", 0.1);
    double T = envd("MAXCUT_T", 1000), P0 = envd("MAXCUT_P0", 0.8);
    double Q = envd("MAXCUT_Q", 0.5);
    int L0 = max(1, (int)(L0f * n)), Lmax = max(L0 + 1, (int)(Lmaxf * n));
    int tmax = max(4, n / 10);
    init_random();
    descent();
    save_best();
    long long omega = 0;
    int L = L0;
    double prev_cut = cut;
    vector<int> masked;
    vector<long long> tabu_until(n, 0);
    long long pstep = 0;
    while (!timeout && elapsed() < deadline) {
      // choose perturbation strength
      if (omega > T) {
        // strong random perturbation
        for (int i = 0; i < Lmax && !timeout; ++i) {
          flip(rng.below(n));
          check_time();
        }
        omega = 0;
        L = L0;
      } else {
        double P = max(exp(-omega / T), P0);
        double r = rng.unif();
        if (r < P) {
          // directed: best non-tabu moves (tabu only within this phase)
          for (int i = 0; i < L && !timeout; ++i) {
            ++pstep;
            // release expired masks
            for (size_t j = 0; j < masked.size();) {
              int u = masked[j];
              if (tabu_until[u] <= pstep) {
                unmask(u);
                masked[j] = masked.back();
                masked.pop_back();
              } else {
                ++j;
              }
            }
            int v = argmax_key();
            if (v < 0) break;
            flip(v);
            if (cut > best_cut + eps) save_best();
            tabu_until[v] = pstep + 3 + rng.below(tmax);
            mask(v);
            masked.push_back(v);
            check_time();
          }
          for (int u : masked) unmask(u);
          masked.clear();
        } else if (r < P + (1 - P) * Q) {
          // recency-based: least recently moved among random samples
          for (int i = 0; i < L && !timeout; ++i) {
            int b = rng.below(n);
            for (int s = 0; s < 4; ++s) {
              int c = rng.below(n);
              if (last_move[c] < last_move[b]) b = c;
            }
            flip(b);
            check_time();
          }
        } else {
          for (int i = 0; i < L && !timeout; ++i) {
            flip(rng.below(n));
            check_time();
          }
        }
      }
      if (timeout) break;
      descent();
      if (cut > best_cut + eps) {
        save_best();
        omega = 0;
      } else {
        ++omega;
      }
      if (fabs(cut - prev_cut) <= eps) L = min(L + 1, Lmax);
      else L = L0;
      prev_cut = cut;
    }
    save_best();
  }
};

// ---------------------------------------------------------------- exact DP
// Max-sum variable elimination (bucket elimination) along a greedy
// min-degree order. Runs only if the simulated order has width <= wmax and
// the total table size stays below a cap; returns false otherwise (or on
// timeout). The resulting assignment is optimal for the kernel.
struct Factor {
  vector<int> vars;
  vector<double> tab;  // index = sum_j a[vars[j]] << j
  bool alive = true;
};

static bool exact_dp(const Graph& g, double time_cap, int wmax, double max_entries,
                     vector<char>* xout, double* val) {
  int n = g.n;
  if (n == 0) return false;
  // Necessary condition: an elimination order of width <= wmax removes at
  // most wmax edges per vertex, so the graph has at most wmax * n edges.
  if ((double)g.adj.size() / 2 > (double)wmax * n) return false;
  // 1. simulate the elimination order (min degree with fill-in). Lists are
  // unsorted with lazy deletion; edge membership is kept in a hash set, so
  // one elimination costs O(d^2) hash operations plus one scan of the
  // eliminated vertex's own list (no rebuilding of neighbours' lists).
  auto ekey = [](int a, int b) {
    if (a > b) std::swap(a, b);
    return ((uint64_t)(uint32_t)a << 32) | (uint32_t)b;
  };
  vector<vector<int>> adj(n);
  std::unordered_set<uint64_t> E;
  E.reserve(g.adj.size() / 2 + 16);
  vector<int> deg(n, 0);
  for (int v = 0; v < n; ++v)
    for (int k = g.off[v]; k < g.off[v + 1]; ++k) {
      int u = g.adj[k];
      if (u > v && E.insert(ekey(v, u)).second) {
        adj[v].push_back(u), adj[u].push_back(v);
        deg[v]++, deg[u]++;
      }
    }
  if (elapsed() > time_cap) return false;
  vector<char> elim(n, 0);
  vector<int> order;
  order.reserve(n);
  std::set<pair<int, int>> pq;
  vector<int> pdeg(deg);  // degree under which a vertex sits in pq
  for (int v = 0; v < n; ++v) pq.insert({deg[v], v});
  double entries = 0;
  long long ops = 0;
  const double fill_cap = 3e7;  // bound on fill edges (memory of E)
  double fill = 0;
  vector<int> nb;
  vector<long long> scope_off(1, 0);  // scopes of the tables, in order
  vector<int> scope;
  while (!pq.empty()) {
    if ((++ops & 63) == 0 && elapsed() > time_cap) return false;
    int v = pq.begin()->second;
    pq.erase(pq.begin());
    if (deg[v] > wmax) return false;  // every remaining vertex is wider
    nb.clear();
    for (int u : adj[v])
      if (!elim[u]) nb.push_back(u);
    entries += ldexp(1.0, (int)nb.size());
    if (entries > max_entries) return false;
    elim[v] = 1;
    order.push_back(v);
    scope_off.push_back(scope_off.back() + (long long)nb.size());
    scope.insert(scope.end(), nb.begin(), nb.end());
    vector<int>().swap(adj[v]);
    for (int a : nb) deg[a]--;
    // make the neighbours a clique
    for (size_t i = 0; i < nb.size(); ++i)
      for (size_t j = i + 1; j < nb.size(); ++j) {
        int a = nb[i], c = nb[j];
        if (E.insert(ekey(a, c)).second) {
          adj[a].push_back(c), adj[c].push_back(a);
          deg[a]++, deg[c]++;
          if (++fill > fill_cap) return false;
        }
      }
    for (int a : nb)
      if (deg[a] != pdeg[a]) {
        pq.erase({pdeg[a], a});
        pdeg[a] = deg[a];
        pq.insert({deg[a], a});
      }
  }
  { std::unordered_set<uint64_t>().swap(E); }
  // Cost estimate of the numeric phase: eliminating v evaluates every factor
  // of its bucket for 2^(d_v+1) assignments. A factor joins the bucket of its
  // first-eliminated variable. If the estimate cannot fit in the time left
  // (at a conservative rate), give up now instead of running into the cap.
  {
    vector<int> ps(n);
    for (int i = 0; i < n; ++i) ps[order[i]] = i;
    vector<double> load(n, 0.0);
    for (int v = 0; v < n; ++v)
      for (int k = g.off[v]; k < g.off[v + 1]; ++k) {
        int u = g.adj[k];
        if (u > v) load[ps[v] < ps[u] ? v : u] += 3;
      }
    for (int i = 0; i < n; ++i) {
      long long b = scope_off[i], e = scope_off[i + 1];
      if (e == b) continue;
      int tgt = scope[b];
      for (long long q = b + 1; q < e; ++q)
        if (ps[scope[q]] < ps[tgt]) tgt = scope[q];
      load[tgt] += (double)(e - b) + 1;
    }
    double cost = 0;
    for (int i = 0; i < n; ++i)
      cost += ldexp(1.0, (int)(scope_off[i + 1] - scope_off[i]) + 1) * load[order[i]];
    double rate = envd("MAXCUT_DPRATE", 5e7);  // conservative evaluations / s
    double left = time_cap - elapsed();
    fprintf(stderr, "dp: order width ok, est. cost %.3g (%.1f s at %.3g/s), %.1f s left\n",
            cost, cost / rate, rate, left);
    if (cost / rate > left) return false;
  }
  // 2. numeric elimination
  vector<int> pos(n);
  for (int i = 0; i < n; ++i) pos[order[i]] = i;
  vector<Factor> F;
  vector<vector<int>> fof(n);  // factor ids containing each vertex
  for (int v = 0; v < n; ++v)
    for (int k = g.off[v]; k < g.off[v + 1]; ++k) {
      int u = g.adj[k];
      if (u <= v) continue;
      Factor f;
      f.vars = {v, u};
      double w = g.w[k];
      f.tab = {0.0, w, w, 0.0};
      fof[v].push_back((int)F.size());
      fof[u].push_back((int)F.size());
      F.push_back(std::move(f));
    }
  double constant = 0;
  vector<vector<int>> bucket(n);
  vector<int> where(n, -1);  // position of a var in the current scope
  for (int i = 0; i < n; ++i) {
    if (elapsed() > time_cap) return false;
    int v = order[i];
    vector<int> fs;
    for (int fid : fof[v])
      if (F[fid].alive) fs.push_back(fid);
    vector<int> S;
    for (int fid : fs)
      for (int u : F[fid].vars)
        if (u != v && where[u] < 0) where[u] = (int)S.size(), S.push_back(u);
    int d = (int)S.size();
    if (d > wmax) {
      for (int u : S) where[u] = -1;
      return false;
    }
    // per factor: bit positions of its vars in (S, v) with v at bit d
    vector<vector<int>> bp(fs.size());
    for (size_t j = 0; j < fs.size(); ++j)
      for (int u : F[fs[j]].vars) bp[j].push_back(u == v ? d : where[u]);
    Factor nf;
    nf.vars = S;
    size_t sz = (size_t)1 << d;
    nf.tab.assign(sz, 0.0);
    // clock check every ~2^20 factor evaluations, so one elimination with a
    // large bucket cannot run far past the cap
    const long long chunk = 1LL << 20;
    long long per_entry = 2 * (long long)fs.size() + 1;
    long long work = 0;
    for (size_t a = 0; a < sz; ++a) {
      work += per_entry;
      if (work >= chunk) {
        work = 0;
        if (elapsed() > time_cap) {
          for (int u : S) where[u] = -1;
          return false;
        }
      }
      double best = -1e300;
      for (int xv = 0; xv < 2; ++xv) {
        size_t full = a | ((size_t)xv << d);
        double sum = 0;
        for (size_t j = 0; j < fs.size(); ++j) {
          const vector<int>& b = bp[j];
          size_t idx = 0;
          for (size_t q = 0; q < b.size(); ++q) idx |= ((full >> b[q]) & 1) << q;
          sum += F[fs[j]].tab[idx];
        }
        best = max(best, sum);
      }
      nf.tab[a] = best;
    }
    for (int u : S) where[u] = -1;
    for (int fid : fs) F[fid].alive = false;
    bucket[v] = fs;
    if (d == 0) {
      constant += nf.tab[0];
    } else {
      int id = (int)F.size();
      for (int u : S) fof[u].push_back(id);
      F.push_back(std::move(nf));
    }
    vector<int>().swap(fof[v]);
  }
  // 3. backtrack in reverse order
  vector<char> x(n, 0), set(n, 0);
  for (int i = n - 1; i >= 0; --i) {
    int v = order[i];
    double bestv = -1e300;
    int bx = 0;
    for (int xv = 0; xv < 2; ++xv) {
      x[v] = (char)xv;
      double sum = 0;
      for (int fid : bucket[v]) {
        const Factor& f = F[fid];
        size_t idx = 0;
        for (size_t q = 0; q < f.vars.size(); ++q) idx |= (size_t)(x[f.vars[q]] & 1) << q;
        sum += f.tab[idx];
      }
      if (sum > bestv) bestv = sum, bx = xv;
    }
    x[v] = (char)bx;
    set[v] = 1;
  }
  *xout = x;
  *val = constant;
  return true;
}

// Final 1-flip descent on the original graph (safety polish after the lift).
static void polish(const Graph& g, vector<char>* xp, double hard_deadline) {
  vector<char>& x = *xp;
  int n = g.n;
  if ((int)x.size() != n) return;
  double maxw = 0;
  for (double w : g.w) maxw = max(maxw, fabs(w));
  double eps = 1e-9 * max(maxw, 1e-300);
  vector<double> gain(n, 0.0);
  for (int v = 0; v < n; ++v)
    for (int k = g.off[v]; k < g.off[v + 1]; ++k)
      gain[v] += (x[g.adj[k]] == x[v]) ? g.w[k] : -g.w[k];
  int flips = 0;
  bool any = true;
  while (any && elapsed() < hard_deadline) {
    any = false;
    for (int v = 0; v < n; ++v) {
      if (gain[v] <= eps) continue;
      x[v] ^= 1;
      gain[v] = -gain[v];
      for (int k = g.off[v]; k < g.off[v + 1]; ++k) {
        int u = g.adj[k];
        gain[u] += (x[u] == x[v]) ? 2 * g.w[k] : -2 * g.w[k];
      }
      any = true;
      ++flips;
    }
  }
  if (flips) fprintf(stderr, "polish: %d flips\n", flips);
}

int main() {
  g_start = chrono::steady_clock::now();
  double limit = envd("MAXCUT_SECONDS", 535.0);
  uint64_t seed = (uint64_t)envd("MAXCUT_SEED", 1);
  Graph g, orig;
  bool parsed = false;
  try {
    parsed = parse_graph(&g);
  } catch (const std::exception& e) {
    fprintf(stderr, "parse failed: %s\n", e.what());
  }
  if (!parsed) {
    fprintf(stderr, "bad input\n");
    return 1;
  }
  vector<char> out(g.n, 0);
  // Everything below is guarded: on an exception (e.g. std::bad_alloc) the
  // current contents of `out` (always a well-formed 0/1 assignment of the
  // original n vertices) are printed instead of aborting without output.
  try {
  Reduction red;
  if (getenv("MAXCUT_NOREDUCE")) {
    red.to_old.resize(g.n);
    for (int i = 0; i < g.n; ++i) red.to_old[i] = i;
  } else {
    Graph tmp;
    reduce_graph(g, &tmp, &red, envd("MAXCUT_REDCAP", 0.05) * limit + 1.0);
    fprintf(stderr, "reduced n %d -> %d, m %zu -> %zu, %.2fs\n", g.n, tmp.n,
            g.adj.size() / 2, tmp.adj.size() / 2, elapsed());
    orig.n = g.n;
    orig.off.swap(g.off), orig.adj.swap(g.adj), orig.w.swap(g.w);
    g.off.swap(tmp.off), g.adj.swap(tmp.adj), g.w.swap(tmp.w), g.n = tmp.n;
  }
  int n = g.n;
  if (n > 0 && !g.adj.empty()) {
    Solver s(g, seed, limit);
    double burerf = envd("MAXCUT_BURERF", 0.0);
    if (s.use_tree && burerf > 0) {
      // warm start from MQLib's rank-2 relaxation heuristic (Burer et al.)
      vector<Instance::InstanceTuple> el;
      el.reserve(g.adj.size() / 2);
      for (int v = 0; v < n; ++v)
        for (int k = g.off[v]; k < g.off[v + 1]; ++k)
          if (g.adj[k] > v)
            el.push_back(make_pair(make_pair(v + 1, g.adj[k] + 1), g.w[k]));
      MaxCutInstance mi(el, n);
      srand((unsigned)seed);
      std::cout.setstate(std::ios::failbit);
      HeuristicFactory factory;
      double budget = max(1.0, burerf * limit - elapsed());
      MaxCutHeuristic* h =
          factory.RunMaxCutHeuristic("BURER2002", mi, budget, false, NULL);
      std::cout.clear();
      if (h) {
        const vector<int>& a = h->get_best_solution().get_assignments();
        if ((int)a.size() == n) {
          s.init_x.resize(n);
          for (int i = 0; i < n; ++i) s.init_x[i] = a[i] > 0;
        }
        delete h;
      }
    }
    bool solved = false;
    if (envd("MAXCUT_NODP", 0) == 0 && g.adj.size() <= 4000000) {
      vector<char> dx;
      double dval = 0;
      double cap = elapsed() + envd("MAXCUT_DPCAP", 0.15) * limit;
      cap = min(cap, elapsed() + 0.5 * max(0.0, limit - elapsed()));
      bool dp_ok = false;
      try {
        dp_ok = exact_dp(g, cap, (int)envd("MAXCUT_DPW", 22), envd("MAXCUT_DPMEM", 3e7), &dx, &dval);
      } catch (const std::exception& e) {
        fprintf(stderr, "dp: abandoned (%s)\n", e.what());
        dp_ok = false;
      }
      if (dp_ok && (int)dx.size() == n) {
        // consistency check: the DP value must equal the cut of its assignment
        double c = 0;
        for (int v = 0; v < n; ++v)
          for (int k = g.off[v]; k < g.off[v + 1]; ++k)
            if (g.adj[k] > v && dx[v] != dx[g.adj[k]]) c += g.w[k];
        double tol = 1e-7 * (1.0 + fabs(c));
        fprintf(stderr, "dp: value %.6f cut %.6f time %.2f\n", dval, c, elapsed());
        if (fabs(c - dval) <= tol) {
          s.best_x = dx;
          s.best_cut = c;
          solved = true;
        }
      } else {
        fprintf(stderr, "dp: skipped at %.2fs\n", elapsed());
      }
    }
    if (!solved) {
      try {
        s.run();
      } catch (const std::exception& e) {
        fprintf(stderr, "search stopped by exception: %s\n", e.what());
      }
    }
    if ((int)s.best_x.size() == n)
      for (int i = 0; i < n; ++i) out[red.to_old[i]] = s.best_x[i];
    fprintf(stderr, "best %.6f (+const %.6f = %.6f) flips %lld tree %d time %.2f\n", s.best_cut, red.constant, s.best_cut + red.constant,
            s.flips, (int)s.use_tree, elapsed());
  }
  red.lift(out);
  if (!orig.adj.empty()) polish(orig, &out, limit + 2.0);
  } catch (const std::exception& e) {
    fprintf(stderr, "stopped by exception: %s; printing the current cut\n", e.what());
  }
  int n = (int)out.size();
  string o;
  o.reserve(2 * (size_t)n);
  for (int i = 0; i < n; ++i) o += (out[i] ? '1' : '0'), o += '\n';
  fwrite(o.data(), 1, o.size(), stdout);
  return 0;
}
