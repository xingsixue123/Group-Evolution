// lift: build Q-resolution refutations from refutations of restricted (purely existential) formulas.
//
//   lift restrict <orig.qdimacs> <assign> <restricted.qdimacs>
//       M|a: clauses satisfied by the assignment a dropped, falsified literals removed.
//       a may assign existential and universal variables; every universal variable occurring in a
//       clause not satisfied by a must be assigned. Exit 3 if some clause becomes empty.
//   lift lift <orig.qdimacs> <assign> <restricted-trace> <proof-out>
//       a single counterexample (2QBF / flattened case): the lifted clause contains only universal
//       literals and is reduced to the empty clause.
//   lift multi <orig.qdimacs> <manifest> <final-trace | -> <proof-out> [ecnf-out]
//       manifest: lines "<assign-file> <trace-file>", one per counterexample k. Each refutation of
//       M|a_k is lifted (removed literals put back); its final clause has outer-existential literals
//       (falsified by a_k) and universal literals; the universal literals are reduced, leaving C_k over
//       the outer existential block. If some C_k is empty, the proof is complete (exit 0). Otherwise,
//       without a final trace (`-`), the CNF {C_k} is written to ecnf-out and the exit code is 4; with a
//       final trace (a refutation of that CNF), the full proof is written (exit 0).
// Lifting: an input clause of a trace is mapped back to an original clause with the same restriction;
// every derived clause gets the union of the removed literals of its premises (all falsified by the
// assignment, so no tautologies arise and every pivot stays an unassigned existential).
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <vector>
#include <unordered_map>
#include <algorithm>
#include <fstream>
#include <iostream>
using std::vector;
using std::string;

struct VecHash {
  size_t operator()(const vector<int>& v) const {
    size_t h = v.size();
    for (int x : v) h = h * 1000003u ^ (size_t)(x + 0x9e3779b9);
    return h;
  }
};

static int nv = 0;
static vector<int> qt;  // 0 none (free), 1 a, 2 e
static vector<std::pair<char, vector<int>>> prefix;
static vector<vector<int>> cls;

static void parse(const char* path) {
  std::ifstream in(path);
  string line;
  vector<int> cur;
  while (std::getline(in, line)) {
    const char* p = line.c_str();
    while (*p == ' ' || *p == '\t') p++;
    if (*p == 'c' || *p == 0 || *p == '\r') continue;
    if (*p == 'p') { sscanf(p, "p cnf %d", &nv); qt.assign(nv + 1, 0); continue; }
    if (*p == 'a' || *p == 'e') {
      char q = *p; p++;
      vector<int> vs; char* e;
      while (true) { long v = strtol(p, &e, 10); if (e == p || v == 0) break; vs.push_back((int)v); if (v <= nv && v > 0) qt[v] = q == 'a' ? 1 : 2; p = e; }
      prefix.push_back({q, vs});
      continue;
    }
    char* e;
    while (true) { long v = strtol(p, &e, 10); if (e == p) break; p = e; if (v == 0) { cls.push_back(cur); cur.clear(); } else cur.push_back((int)v); }
  }
  if (!cur.empty()) cls.push_back(cur);
}

static void readAssign(const char* path, vector<char>& val) {
  val.assign(nv + 1, 0);
  FILE* f = fopen(path, "r");
  long v;
  while (f && fscanf(f, "%ld", &v) == 1) if (v && labs(v) <= nv) val[labs(v)] = v > 0 ? 1 : 2;
  if (f) fclose(f);
}
static inline bool isU(int l) { return qt[abs(l)] == 1; }
static inline bool aTrue(const vector<char>& val, int l) { int a = val[abs(l)]; return a && ((a == 1) == (l > 0)); }

// restricted clause r (sorted, deduplicated) and removed literals rm; false if satisfied/tautological
static bool restrictClause(const vector<char>& val, const vector<int>& c, vector<int>& r, vector<int>* rm) {
  r.clear(); if (rm) rm->clear();
  for (int l : c) {
    if (val[abs(l)]) { if (aTrue(val, l)) return false; if (rm) rm->push_back(l); continue; }
    if (isU(l)) { fprintf(stderr, "lift: universal var %d not assigned\n", abs(l)); exit(2); }
    r.push_back(l);
  }
  std::sort(r.begin(), r.end());
  r.erase(std::unique(r.begin(), r.end()), r.end());
  for (size_t i = 0; i + 1 < r.size(); i++) if (std::binary_search(r.begin() + i + 1, r.end(), -r[i])) return false;
  if (rm) { std::sort(rm->begin(), rm->end()); rm->erase(std::unique(rm->begin(), rm->end()), rm->end()); }
  return true;
}

static FILE* out;
static long nextId;

static void writePrefixAndClauses() {
  vector<char> seen(nv + 1, 0); vector<int> fr;
  for (auto& c : cls) for (int l : c) if (abs(l) <= nv && qt[abs(l)] == 0 && !seen[abs(l)]) { seen[abs(l)] = 1; fr.push_back(abs(l)); }
  if (!fr.empty()) { fprintf(out, "e"); for (int v : fr) fprintf(out, " %d", v); fprintf(out, " 0\n"); }
  for (auto& b : prefix) {
    if (b.second.empty()) continue;
    fprintf(out, "%c", b.first);
    for (int v : b.second) fprintf(out, " %d", v);
    fprintf(out, " 0\n");
  }
  for (size_t i = 0; i < cls.size(); i++) {
    fprintf(out, "%zu 0", i + 1);
    for (int l : cls[i]) fprintf(out, " %d", l);
    fprintf(out, " 0 0\n");
  }
  nextId = cls.size();
}

struct InputInfo { long id; vector<int> removed; vector<int> lits; };  // lits: the full clause in the proof

static vector<int> lvl;  // quantifier level per variable (free variables: -1, outermost)
static void computeLevels() {
  lvl.assign(nv + 1, -1);
  int L = -1; char last = 0;
  for (auto& b : prefix) {
    if (b.second.empty()) continue;
    if (b.first != last) { L++; last = b.first; }
    for (int v : b.second) if (v > 0 && v <= nv) lvl[v] = L;
  }
}
// universal reduction: drop universal literals with no existential literal to their right
static void reduceU(vector<int>& c) {
  int mx = -2;
  for (int l : c) if (qt[abs(l)] != 1) mx = std::max(mx, lvl[abs(l)]);
  size_t j = 0;
  for (size_t i = 0; i < c.size(); i++) if (!(qt[abs(c[i])] == 1 && lvl[abs(c[i])] > mx)) c[j++] = c[i];
  c.resize(j);
}
static const vector<char>* curVal = nullptr;  // assignment of the record being lifted (null: none)
static inline bool assignedVar(int v) { return curVal && v < (int)curVal->size() && (*curVal)[v]; }
static void sortu(vector<int>& c) { std::sort(c.begin(), c.end()); c.erase(std::unique(c.begin(), c.end()), c.end()); }
// resolve a and b (sorted) on their unique clashing existential variable; false if none / not unique / universal clash
static bool resolveOn(const vector<int>& a, const vector<int>& b, vector<int>& r) {
  int piv = 0;
  for (int l : a) if (std::binary_search(b.begin(), b.end(), -l)) {
    if (qt[abs(l)] == 1 || (piv && piv != abs(l))) return false;
    piv = abs(l);
  }
  if (!piv) return false;
  r.clear();
  for (int l : a) if (abs(l) != piv) r.push_back(l);
  for (int l : b) if (abs(l) != piv) r.push_back(l);
  sortu(r);
  return true;
}

// Parse one trace line: returns false for non-constraint lines.
static bool parseLine(const string& line, long& id, long& flag, vector<int>& lits, vector<long>& prem) {
  const char* p = line.c_str();
  while (*p == ' ') p++;
  if (*p == 0 || *p == 'a' || *p == 'e' || *p == 'c' || *p == 'p') return false;
  char* e;
  id = strtol(p, &e, 10); p = e;
  flag = strtol(p, &e, 10); p = e;
  lits.clear(); prem.clear();
  while (true) { long v = strtol(p, &e, 10); if (e == p) break; p = e; if (v == 0) break; lits.push_back((int)v); }
  while (true) { long v = strtol(p, &e, 10); if (e == p) break; p = e; if (v == 0) break; prem.push_back(v); }
  return true;
}

// Lift a trace. inputs: restricted clause key -> (proof id, removed literals, full clause).
// Two passes: the first finds the cone of the first empty clause (only those lines are lifted and
// written), the second lifts. Each chain is replayed on the lifted clauses exactly as the checker
// does it: the first premise is universally reduced, then each resolution step (on the unique
// clashing existential) is followed by universal reduction. The unassigned part of every replayed
// clause must equal the clause in the trace. Clauses are freed after their last use.
// On success returns true with the id and literals of the lifted final (empty-in-trace) clause.
static bool liftTrace(const char* path, std::unordered_map<vector<int>, InputInfo, VecHash>& inputs,
                      long& finalId, vector<int>& finalLits) {
  string line;
  vector<int> lits, R, T; vector<long> prem;
  long id, flag;
  std::unordered_map<long, vector<long>> premOf;  // derived id -> premises
  long emptyId = -1;
  {
    std::ifstream tr(path);
    while (std::getline(tr, line)) {
      if (!parseLine(line, id, flag, lits, prem)) continue;
      if (flag != 0) { fprintf(stderr, "lift: unexpected term in trace\n"); return false; }
      if (prem.empty()) continue;
      premOf[id] = prem;
      if (lits.empty()) { emptyId = id; break; }
    }
  }
  if (emptyId < 0) { fprintf(stderr, "lift: no empty clause in trace\n"); return false; }
  std::unordered_map<long, int> uses;  // needed id -> number of uses by needed derived lines
  {
    vector<long> st{emptyId};
    uses[emptyId] = 0;
    while (!st.empty()) {
      long c = st.back(); st.pop_back();
      auto it = premOf.find(c);
      if (it == premOf.end()) continue;
      for (long q : it->second) { auto u = uses.find(q); if (u == uses.end()) { uses[q] = 1; st.push_back(q); } else u->second++; }
    }
  }
  premOf.clear();
  std::ifstream tr(path);
  std::unordered_map<long, long> idmap;
  std::unordered_map<long, vector<int>> full;  // trace id -> lifted clause (sorted)
  while (std::getline(tr, line)) {
    if (!parseLine(line, id, flag, lits, prem)) continue;
    auto un = uses.find(id);
    if (un == uses.end()) { if (id == emptyId) break; continue; }
    if (prem.empty()) {
      vector<int> k(lits); sortu(k);
      auto it = inputs.find(k);
      if (it == inputs.end()) { fprintf(stderr, "lift: input clause %ld not found\n", id); return false; }
      idmap[id] = it->second.id;
      vector<int> c(it->second.lits); sortu(c);
      full[id] = c;
      continue;
    }
    for (long q : prem) if (!full.count(q)) { fprintf(stderr, "lift: unknown premise %ld\n", q); return false; }
    R = full[prem[0]]; reduceU(R);
    for (size_t pi = 1; pi < prem.size(); pi++) {
      if (!resolveOn(R, full[prem[pi]], T)) { fprintf(stderr, "lift: chain step %zu of %ld has no unique existential pivot\n", pi, id); return false; }
      reduceU(T);
      R.swap(T);
    }
    // consistency: the unassigned part must be the trace's clause
    {
      vector<int> un2, k(lits);
      sortu(k);
      for (int l : R) if (!assignedVar(abs(l))) un2.push_back(l);
      if (un2 != k) { fprintf(stderr, "lift: replayed clause %ld does not match the trace\n", id); return false; }
    }
    long nid = ++nextId;
    fprintf(out, "%ld 0", nid);
    for (int l : R) fprintf(out, " %d", l);
    fprintf(out, " 0");
    for (long q : prem) fprintf(out, " %ld", idmap[q]);
    fprintf(out, " 0\n");
    for (long q : prem) { auto u = uses.find(q); if (--u->second == 0) { full.erase(q); idmap.erase(q); } }
    idmap[id] = nid;
    full[id] = R;
    if (id == emptyId) { finalId = nid; finalLits = R; return true; }
  }
  fprintf(stderr, "lift: trace ended early\n");
  return false;
}

// Build the input map for M|a; returns false and sets emptyIdx if some clause is falsified outright.
static void buildInputs(const vector<char>& val, std::unordered_map<vector<int>, InputInfo, VecHash>& inputs, long& emptyIdx) {
  emptyIdx = -1;
  vector<int> r, rm;
  for (size_t i = 0; i < cls.size(); i++) {
    if (!restrictClause(val, cls[i], r, &rm)) continue;
    if (r.empty() && emptyIdx < 0) emptyIdx = i;
    inputs.emplace(r, InputInfo{(long)i + 1, rm, cls[i]});
  }
}

// Reduce universal literals of a clause that has only outer-existential and universal literals.
static long reduceUniversals(long id, const vector<int>& lits, vector<int>& red) {
  red.clear();
  for (int l : lits) if (!isU(l)) red.push_back(l);
  if (red.size() == lits.size()) return id;
  long nid = ++nextId;
  fprintf(out, "%ld 0", nid);
  for (int l : red) fprintf(out, " %d", l);
  fprintf(out, " 0 %ld 0\n", id);
  return nid;
}

static char obuf[1 << 20];

int main(int argc, char** argv) {
  if (argc >= 4 && string(argv[1]) == "norm") {
    // normalized copy: no comments, free variables bound in an outermost existential block,
    // empty quantifier blocks dropped, clauses unchanged and in the same order
    parse(argv[2]);
    FILE* o = fopen(argv[3], "w");
    if (!o) return 2;
    static char nbuf[1 << 20]; setvbuf(o, nbuf, _IOFBF, sizeof nbuf);
    int mv = nv;
    for (auto& c : cls) for (int l : c) mv = std::max(mv, abs(l));
    vector<char> bound(mv + 1, 0), used(mv + 1, 0);
    for (auto& b : prefix) for (int v : b.second) if (v > 0 && v <= mv) bound[v] = 1;
    for (auto& c : cls) for (int l : c) used[abs(l)] = 1;
    vector<int> fr; for (int v = 1; v <= mv; v++) if (used[v] && !bound[v]) fr.push_back(v);
    fprintf(o, "p cnf %d %zu\n", mv, cls.size());
    if (!fr.empty()) { fprintf(o, "e"); for (int v : fr) fprintf(o, " %d", v); fprintf(o, " 0\n"); }
    for (auto& b : prefix) {
      if (b.second.empty()) continue;
      fprintf(o, "%c", b.first);
      for (int v : b.second) fprintf(o, " %d", v);
      fprintf(o, " 0\n");
    }
    for (auto& c : cls) { for (int l : c) fprintf(o, "%d ", l); fprintf(o, "0\n"); }
    fclose(o);
    return fr.empty() ? 0 : 5;
  }
  if (argc < 5) { fprintf(stderr, "usage\n"); return 2; }
  string mode = argv[1];
  parse(argv[2]);
  computeLevels();
  if (mode == "restrict") {
    vector<char> val; readAssign(argv[3], val);
    FILE* o = fopen(argv[4], "w");
    if (!o) return 2;
    vector<vector<int>> rs; vector<int> r;
    for (auto& c : cls) {
      if (!restrictClause(val, c, r, nullptr)) continue;
      if (r.empty()) { fclose(o); printf("EMPTY\n"); return 3; }
      rs.push_back(r);
    }
    fprintf(o, "p cnf %d %zu\ne", nv, rs.size());
    for (int v = 1; v <= nv; v++) if (qt[v] != 1 && !val[v]) fprintf(o, " %d", v);
    fprintf(o, " 0\n");
    for (auto& c : rs) { for (int l : c) fprintf(o, "%d ", l); fprintf(o, "0\n"); }
    fclose(o);
    return 0;
  }
  if (argc < 6) { fprintf(stderr, "usage\n"); return 2; }
  if (mode == "lift") {
    vector<char> val; readAssign(argv[3], val);
    out = fopen(argv[5], "w");
    if (!out) return 2;
    setvbuf(out, obuf, _IOFBF, sizeof obuf);
    writePrefixAndClauses();
    std::unordered_map<vector<int>, InputInfo, VecHash> inputs;
    long emptyIdx;
    buildInputs(val, inputs, emptyIdx);
    long fid; vector<int> flits, red;
    if (emptyIdx >= 0) { fid = emptyIdx + 1; flits = cls[emptyIdx]; }
    else if ((curVal = &val, !liftTrace(argv[4], inputs, fid, flits))) { fclose(out); return 7; }
    long rid = reduceUniversals(fid, flits, red);
    fclose(out);
    if (!red.empty()) { fprintf(stderr, "lift: final clause has existential literals\n"); return 8; }
    (void)rid;
    return 0;
  }
  if (mode == "multi") {
    // read manifest
    vector<std::pair<string, string>> items;
    {
      std::ifstream mf(argv[3]); string a, t;
      while (mf >> a >> t) items.push_back({a, t});
    }
    bool final = string(argv[4]) != "-";
    out = fopen(argv[5], "w");
    if (!out) return 2;
    setvbuf(out, obuf, _IOFBF, sizeof obuf);
    writePrefixAndClauses();
    std::unordered_map<vector<int>, InputInfo, VecHash> outer;  // C_k key -> id
    vector<vector<int>> Cs;
    for (auto& it : items) {
      vector<char> val; readAssign(it.first.c_str(), val);
      std::unordered_map<vector<int>, InputInfo, VecHash> inputs;
      long emptyIdx;
      buildInputs(val, inputs, emptyIdx);
      long fid; vector<int> flits, red;
      if (emptyIdx >= 0) { fid = emptyIdx + 1; flits = cls[emptyIdx]; }
      else if ((curVal = &val, !liftTrace(it.second.c_str(), inputs, fid, flits))) { fclose(out); return 7; }
      long rid = reduceUniversals(fid, flits, red);
      std::sort(red.begin(), red.end());
      if (red.empty()) { fclose(out); return 0; }  // complete refutation
      if (!outer.count(red)) { outer.emplace(red, InputInfo{rid, {}, red}); Cs.push_back(red); }
    }
    if (!final) {
      fclose(out);
      if (argc < 7) return 2;
      FILE* o = fopen(argv[6], "w");
      if (!o) return 2;
      fprintf(o, "p cnf %d %zu\ne", nv, Cs.size());
      vector<char> used(nv + 1, 0);
      for (auto& c : Cs) for (int l : c) used[abs(l)] = 1;
      for (int v = 1; v <= nv; v++) if (used[v]) fprintf(o, " %d", v);
      fprintf(o, " 0\n");
      for (auto& c : Cs) { for (int l : c) fprintf(o, "%d ", l); fprintf(o, "0\n"); }
      fclose(o);
      return 4;
    }
    long fid; vector<int> flits;
    curVal = nullptr;
    if (!liftTrace(argv[4], outer, fid, flits)) { fclose(out); return 7; }
    fclose(out);
    if (!flits.empty()) return 8;
    return 0;
  }
  fprintf(stderr, "usage\n");
  return 2;
}
