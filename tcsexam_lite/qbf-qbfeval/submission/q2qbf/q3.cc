// q3: 2QBF CEGAR (forall X exists Y. M) with gate-aware expansion refinement.
// Gates (AND, XOR, ITE) whose inputs are universal or X-defined are moved to the abstraction
// ("X-defined", D).  Remaining gates (G) are copied per candidate with the free existentials
// (YF) fixed to the candidate's values (RAReQS-style refinement on the reduced matrix).
// Output on stdout: "FALSE\n<x literals> 0" | "TRUE" | "UNKNOWN" | "UNSUPPORTED".
// Prefixes other than forall-exists are flattened (only FALSE is then reported).
// Exit code: 20 / 10 / 0 / 1.
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
#include <string>
#include <map>
#include <set>
#include <unordered_map>
#include <algorithm>
#include <chrono>
#include "minisat/core/Solver.h"
using namespace Minisat;
using std::vector;

enum { Q_FREE = 0, Q_X = 1, Q_Y = 2, Q_D = 3, Q_G = 4, Q_E = 5 };  // Q_E: outermost existential block

static double now() {
  using namespace std::chrono;
  return duration<double>(steady_clock::now().time_since_epoch()).count();
}

// AND: out <-> AND(ins) (out, ins DIMACS literals).  XOR: var(out) = ins[0] ^ ins[1] ^ par (ins are vars).
struct Gate { bool isxor; int out; vector<int> ins; int par; vector<size_t> defcls; int kind = 0; };  // kind 0 AND, 1 XOR, 2 ITE (out <-> ins[0] ? ins[1] : ins[2])

struct VecHash {
  size_t operator()(const vector<int>& v) const {
    size_t h = v.size();
    for (int x : v) h = h * 1000003u ^ (size_t)(x + 0x9e3779b9);
    return h;
  }
};

static int nv;
static vector<int> qt;
static vector<vector<int>> cls;
static vector<char> isdef;
static vector<Gate> gates;
static vector<int> topo;

static Solver *psx, *psy;
static std::unordered_map<vector<int>, int, VecHash> andhash, xorhash, selhash, itehash;
static const int LTRUE = 0x7ffffff0, LFALSE = -0x7ffffff0;

static inline Lit dLit(int l) { return mkLit(abs(l) - 1, l < 0); }
static inline int neg(int l) { return l == LTRUE ? LFALSE : l == LFALSE ? LTRUE : -l; }
static int newSxVar() { return psx->newVar() + 1; }

static int mkAnd(vector<int>& in) {
  vector<int> r;
  for (int l : in) {
    if (l == LFALSE) return LFALSE;
    if (l == LTRUE) continue;
    r.push_back(l);
  }
  std::sort(r.begin(), r.end());
  r.erase(std::unique(r.begin(), r.end()), r.end());
  for (size_t i = 0; i + 1 < r.size(); i++) if (std::binary_search(r.begin() + i + 1, r.end(), -r[i])) return LFALSE;
  if (r.empty()) return LTRUE;
  if (r.size() == 1) return r[0];
  auto it = andhash.find(r);
  if (it != andhash.end()) return it->second;
  int g = newSxVar();
  vec<Lit> ls;
  ls.push(dLit(g));
  for (int l : r) { psx->addClause(dLit(-g), dLit(l)); ls.push(dLit(-l)); }
  psx->addClause(ls);
  andhash[r] = g;
  return g;
}

static int mkXor(int a, int b) {
  bool p = false;
  if (a == LTRUE || a == LFALSE) { p = a == LTRUE; return p ? neg(b) : b; }
  if (b == LTRUE || b == LFALSE) { p = b == LTRUE; return p ? neg(a) : a; }
  if (a < 0) { a = -a; p = !p; }
  if (b < 0) { b = -b; p = !p; }
  if (a == b) return p ? LTRUE : LFALSE;
  vector<int> k{std::min(a, b), std::max(a, b)};
  int g;
  auto it = xorhash.find(k);
  if (it != xorhash.end()) g = it->second;
  else {
    g = newSxVar();
    // g = a ^ b
    psx->addClause(dLit(-g), dLit(a), dLit(b));
    psx->addClause(dLit(-g), dLit(-a), dLit(-b));
    psx->addClause(dLit(g), dLit(-a), dLit(b));
    psx->addClause(dLit(g), dLit(a), dLit(-b));
    xorhash[k] = g;
  }
  return p ? -g : g;
}

static int mkIte(int s, int t, int e) {
  if (s == LTRUE) return t;
  if (s == LFALSE) return e;
  if (t == e) return t;
  if (t == neg(e)) { int r = mkXor(s, e); return r; }  // s ? -e : e  == s ^ e
  vector<int> in;
  if (t == LTRUE) { in = {neg(s), neg(e)}; return neg(mkAnd(in)); }
  if (t == LFALSE) { in = {neg(s), e}; return mkAnd(in); }
  if (e == LTRUE) { in = {s, neg(t)}; return neg(mkAnd(in)); }
  if (e == LFALSE) { in = {s, t}; return mkAnd(in); }
  if (t == s) { in = {neg(s), neg(e)}; return neg(mkAnd(in)); }      // s ? 1 : e
  if (t == -s) { in = {neg(s), e}; return mkAnd(in); }               // s ? 0 : e
  if (e == s) { in = {s, t}; return mkAnd(in); }                     // s ? t : 0
  if (e == -s) { in = {s, neg(t)}; return neg(mkAnd(in)); }          // s ? t : 1
  if (s < 0) { s = -s; std::swap(t, e); }
  bool p = false;
  if (t < 0) { t = -t; e = -e; p = true; }
  vector<int> k{s, t, e};
  int g;
  auto it = itehash.find(k);
  if (it != itehash.end()) g = it->second;
  else {
    g = newSxVar();
    psx->addClause(dLit(-s), dLit(-t), dLit(g));
    psx->addClause(dLit(-s), dLit(t), dLit(-g));
    psx->addClause(dLit(s), dLit(-e), dLit(g));
    psx->addClause(dLit(s), dLit(e), dLit(-g));
    itehash[k] = g;
  }
  return p ? -g : g;
}

// value of a LOCAL gate (kind 3) given a literal mapping
template <class F> static int mkLocal(const Gate& g, F mapl) {
  vector<int> ors, in;
  for (size_t ci : g.defcls) {
    in.clear();
    for (int l : cls[ci]) if (l != g.out) in.push_back(neg(mapl(l)));
    ors.push_back(neg(mkAnd(in)));
  }
  return neg(mkAnd(ors));
}

static const size_t CANDMAX = 64;  // candidate definitions kept per variable
static void detectGates() {
  isdef.assign(cls.size(), 0);
  std::map<std::pair<int, int>, size_t> binidx;
  for (size_t i = 0; i < cls.size(); i++) if (cls[i].size() == 2) {
    auto k = std::make_pair(std::min(cls[i][0], cls[i][1]), std::max(cls[i][0], cls[i][1]));
    binidx.emplace(k, i);
  }
  auto hasBin = [&](int a, int b) { return binidx.count({std::min(a, b), std::max(a, b)}) > 0; };
  // candidates
  vector<vector<Gate>> cand(nv + 1);  // per output var
  for (size_t i = 0; i < cls.size(); i++) {
    if (cls[i].size() < 2) continue;
    for (int v : cls[i]) {
      if (qt[abs(v)] != Q_Y || cand[abs(v)].size() >= CANDMAX) continue;
      bool ok = true;
      for (int l : cls[i]) if (l != v && !hasBin(-v, -l)) { ok = false; break; }
      if (!ok) continue;
      Gate g; g.isxor = false; g.out = v; g.par = 0;
      g.defcls.push_back(i);
      for (int l : cls[i]) if (l != v) { g.ins.push_back(-l); g.defcls.push_back(binidx[{std::min(-v, -l), std::max(-v, -l)}]); }
      cand[abs(v)].push_back(g);
    }
  }
  {
    std::map<vector<int>, vector<size_t>> tri;
    for (size_t i = 0; i < cls.size(); i++) if (cls[i].size() == 3) {
      vector<int> k{abs(cls[i][0]), abs(cls[i][1]), abs(cls[i][2])};
      std::sort(k.begin(), k.end());
      if (k[0] == k[1] || k[1] == k[2]) continue;
      tri[k].push_back(i);
    }
    for (auto& t : tri) {
      if (t.second.size() < 4) continue;
      for (int par = 0; par < 2; par++) {
        std::set<int> masks; vector<size_t> ids;
        for (size_t i : t.second) {
          int m = 0, nn = 0;
          for (int l : cls[i]) { int pos = std::find(t.first.begin(), t.first.end(), abs(l)) - t.first.begin(); if (l < 0) { m |= 1 << pos; nn++; } }
          if (nn % 2 == par && !masks.count(m)) { masks.insert(m); ids.push_back(i); }
        }
        if (masks.size() != 4) continue;
        // even #neg in all clauses: v0^v1^v2 = 1 ; odd: = 0
        int c = par == 0 ? 1 : 0;
        for (int o = 0; o < 3; o++) {
          int ov = t.first[o];
          if (qt[ov] != Q_Y || cand[ov].size() >= CANDMAX) continue;
          Gate g; g.isxor = true; g.out = ov; g.par = c; g.defcls = ids;
          for (int j = 0; j < 3; j++) if (j != o) g.ins.push_back(t.first[j]);
          cand[ov].push_back(g);
        }
      }
    }
  }
  {
    // ITE: o = s ? t : e  from  (-o -s t) (-o s e) (o -s -t) (o s -e)
    std::unordered_map<int, vector<size_t>> ter;  // literal -> ternary clauses
    std::set<vector<int>> terset;
    for (size_t i = 0; i < cls.size(); i++) if (cls[i].size() == 3) {
      for (int l : cls[i]) ter[l].push_back(i);
      vector<int> k(cls[i]); std::sort(k.begin(), k.end()); terset.insert(k);
    }
    auto has3 = [&](int a, int b, int c) { vector<int> k{a, b, c}; std::sort(k.begin(), k.end()); return terset.count(k) > 0; };
    auto find3 = [&](int a, int b, int c) -> size_t { vector<int> k{a, b, c}; std::sort(k.begin(), k.end());
      for (size_t i : ter[a]) { vector<int> q(cls[i]); std::sort(q.begin(), q.end()); if (q == k) return i; } return (size_t)-1; };
    int nite = 0;
    for (int v = 1; v <= nv; v++) {
      if (qt[v] != Q_Y || cand[v].size() >= CANDMAX) continue;
      int o = v;
      auto itn = ter.find(-o);
      if (itn == ter.end()) continue;
      vector<size_t>& N = itn->second;
      if (N.size() > 50) continue;
      bool found = false;
      for (size_t i1 = 0; i1 < N.size() && !found; i1++) for (size_t i2 = i1 + 1; i2 < N.size() && !found; i2++) {
        vector<int> A, B;
        for (int l : cls[N[i1]]) if (l != -o) A.push_back(l);
        for (int l : cls[N[i2]]) if (l != -o) B.push_back(l);
        if (A.size() != 2 || B.size() != 2) continue;
        for (int ai = 0; ai < 2 && !found; ai++) for (int bi = 0; bi < 2 && !found; bi++) {
          int a = A[ai], b = A[1 - ai], c = B[bi], d = B[1 - bi];
          if (a != -c) continue;
          int s = c, t = b, e = d;   // (-o -s t), (-o s e)
          if (abs(s) == abs(t) || abs(s) == abs(e) || abs(t) == abs(e)) continue;
          if (!has3(o, -s, -t) || !has3(o, s, -e)) continue;
          Gate g; g.isxor = false; g.kind = 2; g.out = o; g.par = 0; g.ins = {s, t, e};
          g.defcls = {N[i1], N[i2], find3(o, -s, -t), find3(o, s, -e)};
          cand[v].push_back(g); found = true; nite++;
        }
      }
    }
    fprintf(stderr, "c ite candidates %d\n", nite);
  }
  {
    // LOCAL: v is defined by its own clauses if (positive clauses minus v) and (negative clauses
    // minus -v) cannot hold together; then v := OR over positive clauses C of AND(-(C \ v)).
    // Only the positive clauses are implied by that definition (kind 3).
    std::unordered_map<int, vector<size_t>> occ;
    for (size_t i = 0; i < cls.size(); i++) for (int l : cls[i]) occ[l].push_back(i);
    int nloc = 0;
    for (int v = 1; v <= nv; v++) {
      if (qt[v] != Q_Y || !cand[v].empty()) continue;
      auto ip = occ.find(v), in = occ.find(-v);
      if (ip == occ.end() || in == occ.end()) continue;
      if (ip->second.size() + in->second.size() > 40) continue;
      Solver s;
      std::unordered_map<int, int> loc;
      auto L = [&](int l) { auto it = loc.find(abs(l)); int x; if (it == loc.end()) { x = s.newVar(); loc[abs(l)] = x; } else x = it->second; return mkLit(x, l < 0); };
      bool ok = true;
      for (auto* side : {&ip->second, &in->second}) for (size_t ci : *side) {
        vec<Lit> cl; bool taut = false;
        for (int l : cls[ci]) { if (abs(l) == v) continue; cl.push(L(l)); }
        (void)taut;
        if (cl.size() == 0) { ok = false; break; }  // unit clause on v: v is constant, leave it
        s.addClause(cl);
      }
      if (!ok || s.solve()) continue;
      Gate g; g.isxor = false; g.kind = 3; g.out = v; g.par = 0; g.defcls = ip->second;
      std::set<int> ins; for (size_t ci : ip->second) for (int l : cls[ci]) if (abs(l) != v) ins.insert(abs(l));
      g.ins.assign(ins.begin(), ins.end());
      cand[v].push_back(g); nloc++;
    }
    fprintf(stderr, "c local definitions %d\n", nloc);
  }
  // choose gates: first X-defined fixpoint, then the rest
  vector<int> chosen(nv + 1, -1);
  auto inputsOk = [&](const Gate& g, bool xonly) {
    for (int l : g.ins) {
      int q = qt[abs(l)];
      if (xonly) { if (q != Q_X && q != Q_D && q != Q_E) return false; }
    }
    return true;
  };
  std::set<size_t> usedTriD;
  bool ch = true;
  while (ch) {
    ch = false;
    for (int v = 1; v <= nv; v++) {
      if (qt[v] != Q_Y) continue;
      for (auto& g : cand[v]) if (inputsOk(g, true) && !(g.isxor && usedTriD.count(g.defcls[0]))) { if (g.isxor) usedTriD.insert(g.defcls[0]); qt[v] = Q_D; chosen[v] = gates.size(); gates.push_back(g); ch = true; break; }
    }
  }
  std::set<size_t> usedTri;
  for (int v = 1; v <= nv; v++) if (chosen[v] >= 0 && gates[chosen[v]].isxor) usedTri.insert(gates[chosen[v]].defcls[0]);
  for (int v = 1; v <= nv; v++) if (qt[v] == Q_Y && chosen[v] < 0)
    for (auto& g : cand[v]) if (!g.isxor && g.kind != 3) { chosen[v] = gates.size(); gates.push_back(g); break; }
  for (int v = 1; v <= nv; v++) if (qt[v] == Q_Y && chosen[v] < 0)
    for (auto& g : cand[v]) if (g.isxor && !usedTri.count(g.defcls[0])) { usedTri.insert(g.defcls[0]); chosen[v] = gates.size(); gates.push_back(g); break; }
  // topological order over chosen gates (iterative DFS); a gate that would close a cycle is dropped
  vector<char> done(gates.size(), 0);   // 0 new, 1 on stack, 2 finished, 3 dropped
  {
    vector<std::pair<int, size_t>> stk;
    for (size_t root = 0; root < gates.size(); root++) {
      if (done[root]) continue;
      stk.push_back({(int)root, 0}); done[root] = 1;
      while (!stk.empty()) {
        int g = stk.back().first; size_t& k = stk.back().second;
        if (k < gates[g].ins.size()) {
          int h = chosen[abs(gates[g].ins[k])]; k++;
          if (h < 0 || done[h] == 2 || done[h] == 3) continue;
          if (done[h] == 1) { done[g] = 3; chosen[abs(gates[g].out)] = -1; stk.pop_back(); continue; }  // cycle: drop g
          done[h] = 1; stk.push_back({h, 0});
          continue;
        }
        if (done[g] == 1) { done[g] = 2; topo.push_back(g); }
        stk.pop_back();
      }
    }
  }
  // local definitions (kind 3) for still-free existentials, accepted only if no input reaches
  // back to the output through accepted gates (so the order stays acyclic)
  {
    vector<int> mark(nv + 1, 0); int stamp = 0;
    for (int v = 1; v <= nv; v++) {
      if (qt[v] != Q_Y || chosen[v] >= 0) continue;
      const Gate* lg = nullptr;
      for (auto& g : cand[v]) if (g.kind == 3) { lg = &g; break; }
      if (!lg) continue;
      stamp++;
      vector<int> st(lg->ins.begin(), lg->ins.end());
      bool cyc = false; long steps = 0;
      while (!st.empty() && !cyc) {
        int w = abs(st.back()); st.pop_back();
        if (w == v) { cyc = true; break; }
        if (mark[w] == stamp) continue;
        mark[w] = stamp;
        if (++steps > 20000) { cyc = true; break; }
        int h = chosen[w];
        if (h >= 0) for (int l : gates[h].ins) st.push_back(abs(l));
      }
      if (cyc) continue;
      chosen[v] = gates.size(); gates.push_back(*lg); done.push_back(2); topo.push_back(gates.size() - 1);
    }
  }
  for (int gi : topo) {
    int v = abs(gates[gi].out);
    if (qt[v] == Q_Y) qt[v] = Q_G;
    for (size_t c : gates[gi].defcls) isdef[c] = 1;
  }
  for (size_t gi = 0; gi < gates.size(); gi++) if (done[gi] != 2) { int v = abs(gates[gi].out); if (qt[v] == Q_D) qt[v] = Q_Y; }
  int nd = 0, ng = 0, ny = 0;
  for (int v = 1; v <= nv; v++) { nd += qt[v] == Q_D; ng += qt[v] == Q_G; ny += qt[v] == Q_Y; }
  int nx = 0; for (auto& g : gates) nx += g.isxor;
  fprintf(stderr, "c gates: X-defined %d, Y-gates %d, free Y %d (xor cand %d), %zu in topo\n", nd, ng, ny, nx, topo.size());
}

int main(int argc, char** argv) {
  if (argc < 2) return 1;
  FILE* f = fopen(argv[1], "r");
  if (!f) return 1;
  double tlim = argc > 2 ? atof(argv[2]) : 1e18;
  double t0 = now();
  psx = new Solver(); psy = new Solver();
  Solver& sx = *psx; Solver& sy = *psy;
  vector<int> blockq;
  vector<int> blk;  // block index per var
  {
    std::string line; char buf[1 << 16]; vector<int> cur; int lastq = 0;
    while (fgets(buf, sizeof buf, f)) {
      line = buf;
      while (!line.empty() && line.back() != '\n' && fgets(buf, sizeof buf, f)) line += buf;
      const char* p = line.c_str();
      while (*p == ' ' || *p == '\t') p++;
      if (*p == 'c' || *p == '\n' || *p == 0 || *p == '\r') continue;
      if (*p == 'p') { sscanf(p, "p cnf %d", &nv); qt.assign(nv + 1, Q_FREE); blk.assign(nv + 1, -1); continue; }
      if (*p == 'a' || *p == 'e') {
        int q = *p == 'a' ? Q_X : Q_Y; p++;
        vector<int> vs; char* e;
        while (true) { long v = strtol(p, &e, 10); if (e == p || v == 0) break; if (v <= nv && v > 0) vs.push_back((int)v); p = e; }
        if (!vs.empty() && q != lastq) { blockq.push_back(q); lastq = q; }
        for (int v : vs) { qt[v] = q; blk[v] = (int)blockq.size() - 1; }
        continue;
      }
      char* e;
      while (true) { long v = strtol(p, &e, 10); if (e == p) break; p = e; if (v == 0) { cls.push_back(cur); cur.clear(); } else cur.push_back((int)v); }
    }
    if (!cur.empty()) cls.push_back(cur);
    fclose(f);
  }
  for (auto& cl : cls) for (int l : cl) if (abs(l) > nv) { printf("UNSUPPORTED\n"); return 1; }
  if (std::find(blockq.begin(), blockq.end(), (int)Q_X) == blockq.end()) { printf("UNSUPPORTED\n"); return 1; }
  // Outer existential block E0 (the first block if existential, plus free variables): handled by an
  // outer abstraction; each counterexample gives a clause over E0 (see lift multi).
  bool anyE0 = false;
  for (int v = 1; v <= nv; v++)
    if (qt[v] == Q_FREE || (qt[v] == Q_Y && blk[v] == 0)) { qt[v] = Q_E; anyE0 = true; }
  // The rest of the prefix is flattened to "forall (all universals) exists (all other existentials)".
  // That makes the formula no easier for the universal player, so FALSE carries over to the original
  // prefix; TRUE does not, and is reported as UNKNOWN.
  vector<int> rest(blockq.begin() + (blockq[0] == Q_Y ? 1 : 0), blockq.end());
  bool exact = rest.size() == 2 && rest[0] == Q_X && !anyE0;
  bool flat = !(rest.size() <= 2 && rest[0] == Q_X);
  if (flat) { tlim *= 0.4; fprintf(stderr, "c flattened prefix (%zu blocks)\n", blockq.size()); }
  for (auto& cl : cls) {
    std::sort(cl.begin(), cl.end(), [](int a, int b) { return abs(a) < abs(b) || (abs(a) == abs(b) && a < b); });
    cl.erase(std::unique(cl.begin(), cl.end()), cl.end());
  }
  detectGates();
  for (int v = 0; v < nv; v++) { sy.newVar(); sx.newVar(); }
  vec<Lit> ls;
  bool trivial_false = false;
  for (auto& cl : cls) { ls.clear(); for (int l : cl) ls.push(dLit(l)); if (!sy.addClause(ls)) trivial_false = true; }
  vector<int> X, YF, E0;
  for (int v = 1; v <= nv; v++) { if (qt[v] == Q_X) X.push_back(v); if (qt[v] == Q_Y) YF.push_back(v); if (qt[v] == Q_E) E0.push_back(v); }
  if (trivial_false) {  // M itself is UNSAT: any assignment is a counterexample
    printf("FALSE 1 0\n");
    for (int v : X) printf("-%d ", v);
    printf("0\n");
    return 20;
  }
  // X-defined gates go into sx, registered in the hash tables so copies can reuse them
  for (int gi : topo) {
    Gate& g = gates[gi];
    if (qt[abs(g.out)] != Q_D) continue;
    for (size_t c : g.defcls) { ls.clear(); for (int l : cls[c]) ls.push(dLit(l)); sx.addClause(ls); }
    if (g.kind == 3) {
      int r = mkLocal(g, [](int l) { return l; });
      if (r == LTRUE) sx.addClause(dLit(g.out));
      else if (r == LFALSE) sx.addClause(dLit(-g.out));
      else { sx.addClause(dLit(-g.out), dLit(r)); sx.addClause(dLit(g.out), dLit(-r)); }
    }
    else if (g.kind == 0) { vector<int> r(g.ins); std::sort(r.begin(), r.end()); andhash.emplace(r, g.out); }
    else if (g.kind == 2) { int s = g.ins[0], t = g.ins[1], e = g.ins[2]; bool p = false; if (s < 0) { s = -s; std::swap(t, e); } if (t < 0) { t = -t; e = -e; p = true; } itehash.emplace(vector<int>{s, t, e}, p ? -g.out : g.out); }
    else { vector<int> k{std::min(g.ins[0], g.ins[1]), std::max(g.ins[0], g.ins[1])}; xorhash.emplace(k, g.par ? -g.out : g.out); }
  }
  vector<int> map(nv + 1, 0);
  for (int v = 1; v <= nv; v++) if (qt[v] == Q_X || qt[v] == Q_D || qt[v] == Q_E) map[v] = v;
  auto mlit = [&](int l) { int m = map[abs(l)]; return l > 0 ? m : neg(m); };
  long it = 0;
  vec<Lit> as;
  vector<int> in, c;
  Solver se;  // outer abstraction over E0: clauses C_k
  for (int v = 0; v < nv; v++) se.newVar();
  vector<vector<int>> records;
  vec<Lit> ea;
  vector<char> inconf(2 * nv + 2, 0);
  auto printFalse = [&](size_t from) {
    printf("FALSE %zu %ld\n", records.size() - from, it);
    for (size_t k = from; k < records.size(); k++) { for (int l : records[k]) printf("%d ", l); printf("0\n"); }
    fprintf(stderr, "c FALSE: it %ld outer %zu sx vars %d time %.1f\n", it, records.size(), sx.nVars(), now() - t0);
  };
  bool needOuter = true;
  while (true) {
    if (now() - t0 > tlim) { printf("UNKNOWN %ld\n", it); return 0; }
    if (needOuter) {
      if (!se.solve()) { printFalse(0); return 20; }
      ea.clear();
      for (int v : E0) ea.push(mkLit(v - 1, se.modelValue(v - 1) == l_False));
      needOuter = false;
    }
    it++;
    if (!sx.solve(ea)) {
      if (!exact) { printf("UNKNOWN inner-true %ld\n", it); return 0; }
      printf("TRUE %ld\n", it); return 10;
    }
    as.clear();
    for (int i = 0; i < ea.size(); i++) as.push(ea[i]);
    for (int v : X) as.push(mkLit(v - 1, sx.modelValue(v - 1) == l_False));
    if (!sy.solve(as)) {
      for (int i = 0; i < sy.conflict.size(); i++) inconf[toInt(sy.conflict[i])] = 1;
      vector<int> rec; vec<Lit> cl;
      for (int i = 0; i < ea.size(); i++) if (inconf[toInt(~ea[i])]) { rec.push_back(sign(ea[i]) ? -(var(ea[i]) + 1) : var(ea[i]) + 1); cl.push(~ea[i]); }
      for (int i = 0; i < sy.conflict.size(); i++) inconf[toInt(sy.conflict[i])] = 0;
      for (int i = ea.size(); i < as.size(); i++) rec.push_back(sign(as[i]) ? -(var(as[i]) + 1) : var(as[i]) + 1);
      records.push_back(rec);
      if (cl.size() == 0) { printFalse(records.size() - 1); return 20; }
      se.addClause(cl);
      needOuter = true;
      continue;
    }
    for (int v : YF) map[v] = sy.modelValue(v - 1) == l_True ? LTRUE : LFALSE;
    for (int gi : topo) {
      Gate& g = gates[gi];
      int v = abs(g.out);
      if (qt[v] != Q_G) continue;
      int r;
      if (g.isxor) { r = mkXor(map[g.ins[0]], map[g.ins[1]]); if (g.par) r = neg(r); map[v] = r; }
      else if (g.kind == 2) { r = mkIte(mlit(g.ins[0]), mlit(g.ins[1]), mlit(g.ins[2])); map[v] = g.out > 0 ? r : neg(r); }
      else if (g.kind == 3) { map[v] = mkLocal(g, mlit); }
      else { in.clear(); for (int l : g.ins) in.push_back(mlit(l)); r = mkAnd(in); map[v] = g.out > 0 ? r : neg(r); }
    }
    ls.clear();
    bool vacuous = false;
    for (size_t i = 0; i < cls.size(); i++) {
      if (isdef[i]) continue;
      c.clear(); bool sat = false;
      for (int l : cls[i]) { int m = mlit(l); if (m == LTRUE) { sat = true; break; } if (m != LFALSE) c.push_back(m); }
      if (sat) continue;
      std::sort(c.begin(), c.end()); c.erase(std::unique(c.begin(), c.end()), c.end());
      bool taut = false;
      for (size_t k = 0; k + 1 < c.size(); k++) if (std::binary_search(c.begin() + k + 1, c.end(), -c[k])) { taut = true; break; }
      if (taut) continue;
      if (c.empty()) { vacuous = true; break; }
      int s;
      if (c.size() == 1) s = -c[0];
      else {
        auto itc = selhash.find(c);
        if (itc != selhash.end()) s = itc->second;
        else { s = newSxVar(); for (int l : c) sx.addClause(dLit(-s), dLit(-l)); selhash[c] = s; }
      }
      ls.push(dLit(s));
    }
    if (!vacuous) sx.addClause(ls);
    if (it % 1000 == 0) fprintf(stderr, "c it %ld refine %d sxvars %d t %.1f\n", it, ls.size(), sx.nVars(), now() - t0);
  }
}
