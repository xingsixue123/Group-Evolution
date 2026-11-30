// cegar2qbf: counterexample search for forall X exists Y formulas (2QBF, QDIMACS).
//
// Finds an assignment X* to the universal block such that the matrix restricted by X* is unsatisfiable
// (the formula is then FALSE). The search is a CEGAR loop in the style of RAReQS: an abstraction solver
// proposes X, a matrix solver answers with Y; the refinement says "X must falsify the matrix under the
// existential choice", where Tseitin-style AND gates detected in the matrix are re-encoded as copies
// (structurally hashed) so that only the non-gate existentials are fixed to their values.
//
// It prints nothing on stdout. Exit codes: 20 = counterexample found and written (as literals) to argv[2];
// 10 = the formula is TRUE (no certificate, the caller must not use it as an answer); 0 = not applicable.
// The caller must still produce a Q-resolution certificate (Qute with forced universal phases).
#include "minisat/core/Solver.h"
#include <cstdio>
#include <string>
#include <cstdlib>
#include <vector>
#include <map>
#include <unordered_map>
#include <algorithm>
#include <functional>
using namespace Minisat;
using std::vector; using std::map; using std::pair;

static int nv = 0;
static vector<vector<int>> cls;
static vector<char> qt;            // per variable: 'a', 'e' or 0 (not quantified)
static vector<pair<char, vector<int>>> blocks;

static bool parse(const char* path) {
  FILE* f = fopen(path, "r");
  if (!f) return false;
  int c; vector<int> cur; bool header = false;
  while ((c = fgetc(f)) != EOF) {
    if (c == ' ' || c == '\t' || c == '\n' || c == '\r') continue;
    if (c == 'c' || c == '%') { while (c != '\n' && c != EOF) c = fgetc(f); continue; }
    if (c == 'p') {
      int a, b;
      if (fscanf(f, " cnf %d %d", &a, &b) != 2) { fclose(f); return false; }
      nv = a; qt.assign(nv + 1, 0); header = true;
      continue;
    }
    if (!header) { fclose(f); return false; }
    if (c == 'a' || c == 'e') {
      char q = (char)c; vector<int> b; int v;
      while (fscanf(f, "%d", &v) == 1 && v != 0) {
        if (v < 0 || v > nv || qt[v]) { fclose(f); return false; }
        qt[v] = q; b.push_back(v);
      }
      if (b.empty()) continue;
      if (!blocks.empty() && blocks.back().first == q) for (int x : b) blocks.back().second.push_back(x);
      else blocks.push_back({q, b});
      continue;
    }
    if (c == '-' || (c >= '0' && c <= '9')) {
      ungetc(c, f);
      int l;
      while (true) {
        int r = fscanf(f, "%d", &l);
        if (r != 1) break;
        if (l == 0) { cls.push_back(cur); cur.clear(); }
        else { if (abs(l) > nv) { fclose(f); return false; } cur.push_back(l); }
      }
      if (!cur.empty()) { cls.push_back(cur); cur.clear(); }
      break;
    }
    fclose(f); return false;
  }
  fclose(f);
  return header;
}

int main(int argc, char** argv) {
  if (argc < 3 || !parse(argv[1])) return 0;
  // optional third argument: maximum number of truth-table inputs (default 3)
  int ttmax = argc > 3 ? atoi(argv[3]) : 3;
  if (ttmax < 0) ttmax = 0;
  if (ttmax > 4) ttmax = 4;
  // Applicable only to forall X exists Y with every clause variable quantified.
  // optional sixth argument "flat": any prefix. All universals become one outer block and all other
  // variables (existential or free) one inner block. This only gives the existential player more
  // information, so a counterexample X* of the flattened formula (matrix|X* unsatisfiable) is also one of
  // the original formula; the caller certifies it on the ORIGINAL prefix (Qute --force-phases X*).
  if (argc > 6 && std::string(argv[6]) == "flat") {
    vector<int> X, Y;
    for (int v = 1; v <= nv; v++) { if (qt[v] == 'a') X.push_back(v); else { qt[v] = 'e'; Y.push_back(v); } }
    if (X.empty() || Y.empty()) return 0;
    blocks.clear(); blocks.push_back({'a', X}); blocks.push_back({'e', Y});
  }
  if (blocks.size() != 2 || blocks[0].first != 'a') return 0;
  for (auto& C : cls) for (int l : C) if (!qt[abs(l)]) return 0;
  // Normalize clauses: drop duplicates, skip tautologies.
  {
    vector<vector<int>> keep;
    for (auto& C : cls) {
      std::sort(C.begin(), C.end()); C.erase(std::unique(C.begin(), C.end()), C.end());
      bool taut = false;
      for (int l : C) if (std::binary_search(C.begin(), C.end(), -l)) { taut = true; break; }
      if (!taut) keep.push_back(C);
    }
    cls.swap(keep);
  }
  int nc = cls.size();
  auto li = [](int l) { return l > 0 ? 2 * l : 2 * (-l) + 1; };
  vector<vector<int>> occ(2 * nv + 2);
  for (int i = 0; i < nc; i++) for (int l : cls[i]) occ[li(l)].push_back(i);

  // AND gates over existential outputs: d <-> AND(l1..lk) from (d v -l1 v .. v -lk) and (-d v li).
  vector<int> gout(nv + 1, 0);           // literal d, 0 if variable not defined
  vector<vector<int>> gin(nv + 1);        // input literals li
  vector<vector<int>> gcl(nv + 1);        // clause indices of the definition
  vector<char> mark(2 * nv + 2, 0);
  vector<int> ttable(nv + 1, 0);           // bit s of ttable[v]: value of v under assignment s of gin[v]
  vector<char> istt(nv + 1, 0);
  vector<char> gfree(nv + 1, 0);           // grounded mode: left free on purpose (no definition later either)
  // optional fifth argument "g" or "h": grounded definitions first. A definition is accepted only when all of its
  // inputs are universal, already defined, or existentials without any candidate definition (rounds until
  // nothing changes). These definitions have no cycles and depend much less on the variable numbering than
  // the detection below, which then handles the remaining existentials.
  if (argc > 5 && (argv[5][0] == 'g' || argv[5][0] == 'h')) {
    const bool hub = argv[5][0] == 'h';
    struct Cand { int d; vector<int> ins; vector<int> cl; bool tt; int table; };
    vector<vector<Cand>> cand(nv + 1);
    vector<int> stamp(nv + 1, 0); int stampc = 0;
    for (int v = 1; v <= nv; v++) {
      if (qt[v] != 'e') continue;
      for (int s = 1; s >= -1; s -= 2) {
        int d = s * v; vector<int> bl;
        for (int ci : occ[li(-d)]) if (cls[ci].size() == 2) {
          int o = cls[ci][0] == -d ? cls[ci][1] : cls[ci][0];
          if (!mark[li(o)]) { mark[li(o)] = 1; bl.push_back(o); }
        }
        for (int ci : occ[li(d)]) {
          auto& C = cls[ci];
          if (C.size() < 2 || C.size() > 64) continue;
          bool ok = true;
          for (int l : C) if (l != d && !mark[li(-l)]) { ok = false; break; }
          if (!ok) continue;
          Cand c; c.d = d; c.tt = false; c.table = 0; c.cl.push_back(ci);
          for (int l : C) if (l != d) c.ins.push_back(-l);
          for (int bi : occ[li(-d)]) if (cls[bi].size() == 2) {
            int o = cls[bi][0] == -d ? cls[bi][1] : cls[bi][0];
            if (std::find(c.ins.begin(), c.ins.end(), o) != c.ins.end()) c.cl.push_back(bi);
          }
          cand[v].push_back(c);
          if (cand[v].size() >= 8) break;
        }
        for (int o : bl) mark[li(o)] = 0;
      }
      vector<int> small;
      for (int s = 1; s >= -1; s -= 2) for (int ci : occ[li(s * v)]) if (cls[ci].size() <= 4) small.push_back(ci);
      if (small.size() < 2 || small.size() > 40) continue;
      vector<vector<int>> cs;
      auto addcand = [&](vector<int> S) {
        std::sort(S.begin(), S.end()); S.erase(std::unique(S.begin(), S.end()), S.end());
        if (S.empty() || (int)S.size() > ttmax) return;
        for (auto& c : cs) if (c == S) return;
        cs.push_back(S);
      };
      for (size_t a = 0; a < small.size(); a++) {
        vector<int> S; for (int l : cls[small[a]]) if (abs(l) != v) S.push_back(abs(l));
        addcand(S);
        for (size_t b = a + 1; b < small.size(); b++) {
          vector<int> T = S; for (int l : cls[small[b]]) if (abs(l) != v) T.push_back(abs(l));
          addcand(T);
        }
      }
      std::sort(cs.begin(), cs.end(), [](const vector<int>& x, const vector<int>& y) { return x.size() < y.size(); });
      for (auto& S : cs) {
        bool okv = true; for (int x : S) if (!qt[x]) okv = false;
        if (!okv) continue;
        stampc++; for (int x : S) stamp[x] = stampc; stamp[v] = stampc;
        vector<int> defc;
        for (int ci : small) { bool in = true; for (int l : cls[ci]) if (stamp[abs(l)] != stampc) { in = false; break; } if (in) defc.push_back(ci); }
        if (defc.empty()) continue;
        int k = S.size(), table = 0; bool func = true;
        for (int sg = 0; sg < (1 << k) && func; sg++) {
          int allowed = 0;
          for (int yv = 0; yv < 2; yv++) {
            bool sat = true;
            for (int ci : defc) {
              bool csat = false;
              for (int l : cls[ci]) {
                int x = abs(l); bool val;
                if (x == v) val = yv; else { int idx = std::find(S.begin(), S.end(), x) - S.begin(); val = (sg >> idx) & 1; }
                if ((l > 0) == val) { csat = true; break; }
              }
              if (!csat) { sat = false; break; }
            }
            if (sat) allowed |= 1 << yv;
          }
          if (allowed == 1) ; else if (allowed == 2) table |= 1 << sg; else func = false;
        }
        if (!func) continue;
        Cand c; c.d = v; c.tt = true; c.table = table; c.ins = S; c.cl = defc;
        cand[v].push_back(c);
      }
    }
    vector<char> grounded(nv + 1, 0);
    for (int v = 1; v <= nv; v++) if (qt[v] == 'a' || (qt[v] == 'e' && cand[v].empty())) grounded[v] = 1;
    // worklist: a variable is re-examined when one of its candidates' inputs becomes grounded
    vector<vector<int>> rev(nv + 1);
    for (int v = 1; v <= nv; v++) for (auto& c : cand[v]) for (int l : c.ins) rev[abs(l)].push_back(v);
    vector<int> work;
    for (int v = nv; v >= 1; v--) if (!grounded[v] && !cand[v].empty()) work.push_back(v);
    for (int stalls = 0; stalls < 20000; stalls++) {
      while (!work.empty()) {
        int v = work.back(); work.pop_back();
        if (grounded[v]) continue;
        for (auto& c : cand[v]) {
          bool ok = true;
          for (int l : c.ins) if (!grounded[abs(l)]) { ok = false; break; }
          if (!ok) continue;
          gout[v] = c.d; gin[v] = c.ins; gcl[v] = c.cl; istt[v] = c.tt; ttable[v] = c.table;
          grounded[v] = 1;
          for (int w : rev[v]) if (!grounded[w]) work.push_back(w);
          break;
        }
      }
      // stalled (definitions that only wait for each other): leave one variable free and go on. Mode g
      // prefers the one with the fewest candidate definitions, then the one most other candidates wait for;
      // mode h ("hub") prefers the one most other candidates wait for.
      int best = 0;
      for (int v = 1; v <= nv; v++) {
        if (grounded[v] || cand[v].empty()) continue;
        bool better;
        if (!best) better = true;
        else if (hub) better = rev[v].size() > rev[best].size();
        else better = cand[v].size() < cand[best].size() ||
                      (cand[v].size() == cand[best].size() && rev[v].size() > rev[best].size());
        if (better) best = v;
      }
      if (!best) break;
      grounded[best] = 1; gfree[best] = 1;
      for (int w : rev[best]) if (!grounded[w]) work.push_back(w);
    }
  }
  for (int v = 1; v <= nv; v++) {
    if (qt[v] != 'e' || gout[v] || gfree[v]) continue;
    for (int s = 1; s >= -1 && !gout[v]; s -= 2) {
      int d = s * v; vector<int> bl;
      for (int ci : occ[li(-d)]) if (cls[ci].size() == 2) {
        int o = cls[ci][0] == -d ? cls[ci][1] : cls[ci][0];
        if (!mark[li(o)]) { mark[li(o)] = 1; bl.push_back(o); }
      }
      for (int ci : occ[li(d)]) {
        auto& C = cls[ci];
        if (C.size() < 2) continue;
        bool ok = true;
        for (int l : C) if (l != d && !mark[li(-l)]) { ok = false; break; }
        if (!ok) continue;
        gout[v] = d; gcl[v].push_back(ci);
        for (int l : C) if (l != d) gin[v].push_back(-l);
        for (int bi : occ[li(-d)]) if (cls[bi].size() == 2) {
          int o = cls[bi][0] == -d ? cls[bi][1] : cls[bi][0];
          if (std::find(gin[v].begin(), gin[v].end(), o) != gin[v].end()) gcl[v].push_back(bi);
        }
        break;
      }
      for (int o : bl) mark[li(o)] = 0;
    }
  }
  // Truth-table definitions for the remaining existentials: v = f(S) with |S| <= 3, read off the clauses over
  // S + {v} (S from one clause or the union of two clauses mentioning v); accepted only if every assignment of S
  // allows exactly one value of v. Catches XOR, ITE, majority and similar small gates.
  {
    vector<int> stamp(nv + 1, 0); int stampc = 0;
    for (int v = 1; v <= nv; v++) {
      if (qt[v] != 'e' || gout[v] || gfree[v]) continue;
      vector<int> small;
      for (int s = 1; s >= -1; s -= 2) for (int ci : occ[li(s * v)]) if (cls[ci].size() <= 4) small.push_back(ci);
      if (small.size() < 2 || small.size() > 40) continue;
      vector<vector<int>> cands;
      auto addcand = [&](vector<int> S) {
        std::sort(S.begin(), S.end()); S.erase(std::unique(S.begin(), S.end()), S.end());
        if (S.empty() || (int)S.size() > ttmax) return;
        for (auto& c : cands) if (c == S) return;
        cands.push_back(S);
      };
      for (size_t a = 0; a < small.size(); a++) {
        vector<int> S; for (int l : cls[small[a]]) if (abs(l) != v) S.push_back(abs(l));
        addcand(S);
        for (size_t b = a + 1; b < small.size(); b++) {
          vector<int> T = S; for (int l : cls[small[b]]) if (abs(l) != v) T.push_back(abs(l));
          addcand(T);
        }
      }
      std::sort(cands.begin(), cands.end(), [](const vector<int>& x, const vector<int>& y) { return x.size() < y.size(); });
      for (auto& S : cands) {
        bool okv = true; for (int x : S) if (!qt[x]) okv = false;
        if (!okv) continue;
        stampc++; for (int x : S) stamp[x] = stampc; stamp[v] = stampc;
        vector<int> defc;
        for (int ci : small) { bool in = true; for (int l : cls[ci]) if (stamp[abs(l)] != stampc) { in = false; break; } if (in) defc.push_back(ci); }
        if (defc.empty()) continue;
        int k = S.size(), table = 0; bool func = true;
        for (int sg = 0; sg < (1 << k) && func; sg++) {
          int allowed = 0;
          for (int yv = 0; yv < 2; yv++) {
            bool sat = true;
            for (int ci : defc) {
              bool cs = false;
              for (int l : cls[ci]) {
                int x = abs(l); bool val;
                if (x == v) val = yv; else { int idx = std::find(S.begin(), S.end(), x) - S.begin(); val = (sg >> idx) & 1; }
                if ((l > 0) == val) { cs = true; break; }
              }
              if (!cs) { sat = false; break; }
            }
            if (sat) allowed |= 1 << yv;
          }
          if (allowed == 1) ; else if (allowed == 2) table |= 1 << sg; else func = false;
        }
        if (!func) continue;
        gout[v] = v; istt[v] = 1; ttable[v] = table;
        gin[v].clear(); for (int x : S) gin[v].push_back(x);
        gcl[v] = defc;
        break;
      }
    }
  }
  // Break cycles among gate definitions (iterative DFS; a gate closing a cycle is dropped).
  {
    vector<int> state(nv + 1, 0);
    for (int v = 1; v <= nv; v++) {
      if (!gout[v] || state[v]) continue;
      vector<pair<int, int>> st; st.push_back({v, 0}); state[v] = 1;
      while (!st.empty()) {
        int u = st.back().first; int& k = st.back().second;
        if (gout[u] && k < (int)gin[u].size()) {
          int w = abs(gin[u][k++]);
          if (gout[w]) {
            if (state[w] == 1) gout[u] = 0;
            else if (state[w] == 0) { state[w] = 1; st.push_back({w, 0}); }
          }
        } else { state[u] = 2; st.pop_back(); }
      }
    }
  }
  vector<char> isgcl(nc, 0);
  for (int v = 1; v <= nv; v++) if (gout[v]) for (int ci : gcl[v]) isgcl[ci] = 1;
  vector<int> R;
  for (int i = 0; i < nc; i++) if (!isgcl[i]) R.push_back(i);

  auto L = [](int l) { return mkLit(abs(l) - 1, l < 0); };
  Solver SY, SX;
  // optional fourth argument: seed for random decision polarities in the abstraction solver (0 = off)
  if (argc > 4 && atoi(argv[4]) > 0) { SX.rnd_pol = true; SX.random_seed = atoi(argv[4]); }
  for (int i = 0; i < nv; i++) { SY.newVar(); SX.newVar(); }
  for (auto& C : cls) { vec<Lit> v; for (int l : C) v.push(L(l)); if (!SY.addClause(v)) break; }
  if (!SY.okay()) {
    // matrix unsatisfiable on its own: any X is a counterexample
    FILE* o = fopen(argv[2], "w"); if (!o) return 0;
    for (int x : blocks[0].second) fprintf(o, "%d ", -x);
    fprintf(o, "0\n"); fclose(o); return 20;
  }

  const int CT = 1 << 30, CF = -(1 << 30);
  struct VecHash { size_t operator()(const vector<int>& v) const { size_t h = v.size(); for (int x : v) h = h * 1000003u ^ (size_t)(unsigned)x; return h; } };
  std::unordered_map<vector<int>, int, VecHash> andhash, tvhash;
  auto newv = [&]() { return SX.newVar() + 1; };
  auto addcl = [&](const vector<int>& c) { vec<Lit> v; for (int l : c) v.push(L(l)); SX.addClause(v); };
  auto neg = [&](int r) { return r == CT ? CF : r == CF ? CT : -r; };
  vector<int> memo(nv + 1, 0), stamp(nv + 1, -1);
  vector<char> Eval(nv + 1, 0);
  int iter = 0;
  // AND node over abstraction literals/constants, structurally hashed.
  auto mkand = [&](vector<int> ins) -> int {
    vector<int> keep;
    for (int x : ins) { if (x == CF) return CF; if (x != CT) keep.push_back(x); }
    std::sort(keep.begin(), keep.end()); keep.erase(std::unique(keep.begin(), keep.end()), keep.end());
    for (size_t i = 0; i < keep.size(); i++) if (std::binary_search(keep.begin(), keep.end(), -keep[i])) return CF;
    if (keep.empty()) return CT;
    if (keep.size() == 1) return keep[0];
    auto it = andhash.find(keep);
    if (it != andhash.end()) return it->second;
    int g = newv();
    for (int x : keep) addcl({-g, x});
    vector<int> lc{g}; for (int x : keep) lc.push_back(-x); addcl(lc);
    andhash[keep] = g;
    return g;
  };
  // Map a matrix literal to an abstraction literal (or constant) under the current existential choice.
  std::function<int(int)> mapl = [&](int l) -> int {
    int v = abs(l), r;
    if (qt[v] == 'a') r = v;
    else if (!gout[v]) r = Eval[v] ? CT : CF;
    else if (stamp[v] == iter) r = memo[v];
    else {
      if (istt[v]) {
        // v = OR over the table's true rows of AND(row literals)
        int k = gin[v].size(); vector<int> m(k);
        for (int i = 0; i < k; i++) m[i] = mapl(gin[v][i]);
        vector<int> rows; bool any_true = false;
        for (int sg = 0; sg < (1 << k) && !any_true; sg++) {
          if (!((ttable[v] >> sg) & 1)) continue;
          vector<int> lits;
          for (int i = 0; i < k; i++) lits.push_back(((sg >> i) & 1) ? m[i] : neg(m[i]));
          int a = mkand(lits);
          if (a == CT) any_true = true; else if (a != CF) rows.push_back(neg(a));
        }
        r = any_true ? CT : neg(mkand(rows));
      } else {
        vector<int> ins;
        for (int x : gin[v]) { int m = mapl(x); if (m == CF) { ins.assign(1, CF); break; } ins.push_back(m); }
        int out = mkand(ins);
        r = gout[v] > 0 ? out : neg(out);
      }
      memo[v] = r; stamp[v] = iter;
    }
    return l < 0 ? neg(r) : r;
  };

  auto& X = blocks[0].second;
  auto& Y = blocks[1].second;
  while (true) {
    if (!SX.solve()) return 10;
    vec<Lit> as;
    for (int x : X) as.push(mkLit(x - 1, SX.modelValue(x - 1) == l_False));
    if (!SY.solve(as)) {
      FILE* o = fopen(argv[2], "w"); if (!o) return 0;
      for (int x : X) fprintf(o, "%d ", SX.modelValue(x - 1) == l_False ? -x : x);
      fprintf(o, "0\n"); fclose(o);
      return 20;
    }
    iter++;
    for (int y : Y) Eval[y] = SY.modelValue(y - 1) == l_True;
    vector<int> ref;
    for (int ci : R) {
      vector<int> m; bool sat = false;
      for (int l : cls[ci]) { int x = mapl(l); if (x == CT) { sat = true; break; } if (x == CF) continue; m.push_back(x); }
      if (sat) continue;
      if (m.empty()) continue;  // cannot happen for a model of the matrix
      std::sort(m.begin(), m.end()); m.erase(std::unique(m.begin(), m.end()), m.end());
      if (m.size() == 1) { ref.push_back(-m[0]); continue; }
      auto it = tvhash.find(m); int t;
      if (it != tvhash.end()) t = it->second;
      else { t = newv(); for (int x : m) addcl({-t, -x}); tvhash[m] = t; }
      ref.push_back(t);
    }
    addcl(ref);
  }
}
