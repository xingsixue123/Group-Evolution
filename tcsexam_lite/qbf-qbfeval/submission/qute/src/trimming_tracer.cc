#include "trimming_tracer.hh"
#include "constraint_DB.hh"
#include "variable_data.hh"
#include "qcdcl.hh"

#include <cstdlib>
#include <cstring>
#include <string>

namespace Qute {

TrimmingTracer::TrimmingTracer(QCDCL_solver& solver, uint64_t memory_limit_bytes): solver(solver), stored_bytes(0), memory_limit_bytes(memory_limit_bytes), dangling(false), bitset_words(0) {
  nodes.push_back(Node{nullptr, 0, 0, 0, 0, 0});
}

template <class F> void TrimmingTracer::forEachLiteral(const Node& node, F f) const {
  if (!node.bitset) {
    for (uint32_t i = 0; i < node.nr_literals; i++) {
      Literal l;
      l.x = node.data[i];
      f(l);
    }
    return;
  }
  for (uint32_t w = 0; w < bitset_words; w++) {
    uint32_t word = static_cast<uint32_t>(node.data[w]);
    while (word) {
      int b = __builtin_ctz(word) & ~1;
      Variable v = w * 16 + b / 2;
      f(mkLiteral(v, (word >> (b + 1)) & 1));
      word &= ~(3u << b);
    }
  }
}

TrimmingTracer::~TrimmingTracer() {
  for (auto& node: nodes) {
    free(node.data);
  }
}

template <class LiteralContainer> uint32_t TrimmingTracer::addNode(LiteralContainer& literals, ConstraintType constraint_type, const vector<uint32_t>& premise_ids, bool alive) {
  Node node;
  node.nr_literals = 0;
  for (auto& l: literals) {
    (void)l;
    node.nr_literals++;
  }
  node.nr_premises = premise_ids.size();
  node.references = alive ? 1 : 0;
  node.type = (constraint_type == ConstraintType::clauses ? 0 : 1);
  if (bitset_words == 0) {
    bitset_words = (solver.variable_data_store->lastVariable() + 16) / 16;
  }
  node.bitset = node.nr_literals > bitset_words;
  uint32_t total = literalWords(node) + node.nr_premises;
  node.data = total ? static_cast<int32_t*>(malloc(sizeof(int32_t) * total)) : nullptr;
  uint32_t i = 0;
  if (node.bitset) {
    std::memset(node.data, 0, sizeof(int32_t) * bitset_words);
    for (auto& l: literals) {
      Variable v = var(l);
      uint32_t word = static_cast<uint32_t>(node.data[v / 16]);
      uint32_t shift = 2 * (v % 16);
      if ((word >> shift) & 1u) {
        node.bitset = false; // both polarities (long-distance): use the list form
        break;
      }
      uint32_t bits = 1u | (sign(l) ? 2u : 0u);
      node.data[v / 16] = static_cast<int32_t>(word | (bits << shift));
    }
    i = bitset_words;
  }
  if (!node.bitset) {
    if (total < node.nr_literals + node.nr_premises) {
      total = node.nr_literals + node.nr_premises;
      node.data = static_cast<int32_t*>(realloc(node.data, sizeof(int32_t) * total));
    }
    i = 0;
    for (auto& l: literals) {
      node.data[i++] = l.x;
    }
  }
  for (auto id: premise_ids) {
    node.data[i++] = static_cast<int32_t>(id);
    if (nodes[id].references == 0) {
      dangling = true; // premise was already freed: the proof would be broken
    }
    nodes[id].references++;
  }
  stored_bytes += sizeof(int32_t) * total + sizeof(Node);
  nodes.push_back(node);
  return nodes.size() - 1;
}

void TrimmingTracer::notifyStart() {
  vector<uint32_t> no_premises;
  for (auto& constraint_type: constraint_types) {
    for (auto it = solver.constraint_database->constraintReferencesBegin(constraint_type, false);
         it != solver.constraint_database->constraintReferencesEnd(constraint_type, false);
         ++it) {
      Constraint& c = solver.constraint_database->getConstraint(*it, constraint_type);
      c.id() = addNode(c, constraint_type, no_premises, true);
    }
  }
}

void TrimmingTracer::traceConstraint(vector<Literal>& literals, ConstraintType constraint_type, vector<uint32_t>& premise_ids) {
  // The final empty constraint: keep it forever.
  addNode(literals, constraint_type, premise_ids, true);
  flushIntermediates();
}

void TrimmingTracer::traceConstraint(Constraint& c, ConstraintType constraint_type, vector<uint32_t>& premise_ids) {
  c.id() = addNode(c, constraint_type, premise_ids, true);
  flushIntermediates();
}

uint32_t TrimmingTracer::traceIntermediate(vector<Literal>& literals, ConstraintType constraint_type, vector<uint32_t>& premise_ids) {
  uint32_t id = addNode(literals, constraint_type, premise_ids, true);
  pending_intermediates.push_back(id);
  return id;
}

void TrimmingTracer::flushIntermediates() {
  // Drop the temporary reference of each intermediate resolvent; those used as premises stay alive.
  vector<uint32_t> pending;
  pending.swap(pending_intermediates);
  for (uint32_t id: pending) {
    decrement(id);
  }
}

void TrimmingTracer::traceConstraint(Constraint& c, ConstraintType constraint_type) {
  vector<uint32_t> no_premises;
  c.id() = addNode(c, constraint_type, no_premises, true);
}

void TrimmingTracer::release(uint32_t id) {
  if (id == 0 || id >= nodes.size()) {
    return;
  }
  decrement(id);
}

void TrimmingTracer::decrement(uint32_t id) {
  work_stack.clear();
  work_stack.push_back(id);
  while (!work_stack.empty()) {
    uint32_t current = work_stack.back();
    work_stack.pop_back();
    Node& node = nodes[current];
    if (node.references == 0) {
      continue; // should not happen
    }
    if (--node.references > 0) {
      continue;
    }
    for (uint32_t i = 0; i < node.nr_premises; i++) {
      work_stack.push_back(static_cast<uint32_t>(node.data[literalWords(node) + i]));
    }
    stored_bytes -= sizeof(int32_t) * (literalWords(node) + node.nr_premises);
    free(node.data);
    node.data = nullptr;
  }
}

static inline char* writeInt(char* p, int64_t value) {
  char buffer[24];
  int n = 0;
  bool negative = value < 0;
  uint64_t v = negative ? -value : value;
  do {
    buffer[n++] = '0' + (v % 10);
    v /= 10;
  } while (v);
  if (negative) {
    *p++ = '-';
  }
  while (n) {
    *p++ = buffer[--n];
  }
  *p++ = ' ';
  return p;
}

bool TrimmingTracer::writeProof(FILE* out) {
  uint32_t root = nodes.size() - 1;
  if (root == 0 || dangling) {
    return false;
  }
  // Mark the cone of the root. Premises always have smaller ids.
  vector<uint32_t> new_id(nodes.size(), 0);
  new_id[root] = 1;
  for (uint32_t id = root; id >= 1; id--) {
    if (!new_id[id]) {
      continue;
    }
    Node& node = nodes[id];
    for (uint32_t i = 0; i < node.nr_premises; i++) {
      new_id[node.data[literalWords(node) + i]] = 1;
    }
  }
  uint32_t counter = 0;
  for (uint32_t id = 1; id <= root; id++) {
    if (new_id[id]) {
      new_id[id] = ++counter;
    }
  }
  // Variable names (original numbering).
  Variable last = solver.variable_data_store->lastVariable();
  vector<int64_t> name(last + 1, 0);
  for (Variable v = 1; v <= last; v++) {
    name[v] = std::atoll(solver.variable_data_store->originalName(v).c_str());
  }
  std::string prefix;
  for (Variable v = 1; v <= last; v++) {
    bool v_type = solver.variable_data_store->varType(v);
    if (v == 1 || v_type != solver.variable_data_store->varType(v-1)) {
      prefix += (v_type ? "a " : "e ");
    }
    prefix += solver.variable_data_store->originalName(v) + " ";
    if (v == last || v_type != solver.variable_data_store->varType(v+1)) {
      prefix += "0 \n";
    }
  }
  if (fwrite(prefix.data(), 1, prefix.size(), out) != prefix.size()) {
    return false;
  }
  vector<char> buffer;
  for (uint32_t id = 1; id <= root; id++) {
    if (!new_id[id]) {
      continue;
    }
    Node& node = nodes[id];
    size_t needed = 24 * (node.nr_literals + node.nr_premises + 6);
    if (buffer.size() < needed) {
      buffer.resize(needed);
    }
    char* p = buffer.data();
    p = writeInt(p, new_id[id]);
    p = writeInt(p, node.type);
    forEachLiteral(node, [&](Literal l) {
      int64_t n = name[var(l)];
      p = writeInt(p, sign(l) ? n : -n);
    });
    *p++ = '0';
    *p++ = ' ';
    for (uint32_t i = 0; i < node.nr_premises; i++) {
      p = writeInt(p, new_id[node.data[literalWords(node) + i]]);
    }
    *p++ = '0';
    *p++ = '\n';
    size_t length = p - buffer.data();
    if (fwrite(buffer.data(), 1, length, out) != length) {
      return false;
    }
  }
  return fflush(out) == 0;
}

}
