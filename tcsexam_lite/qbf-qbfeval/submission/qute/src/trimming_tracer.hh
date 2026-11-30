#ifndef trimming_tracer_hh
#define trimming_tracer_hh

#include <cstdint>
#include <cstdio>
#include <vector>
#include "tracer.hh"

namespace Qute {

class QCDCL_solver;

/* Keeps the proof DAG in memory instead of streaming it. Every node is
 * reference counted: one reference while the constraint is in the
 * database, one per retained node that uses it as a premise. Nodes whose
 * count drops to zero are freed, and at the end only the cone of the final
 * (empty) constraint is written, renumbered from 1. */
class TrimmingTracer: public Tracer {

public:
  TrimmingTracer(QCDCL_solver& solver, uint64_t memory_limit_bytes);
  virtual ~TrimmingTracer();
  virtual void notifyStart();
  virtual void traceConstraint(vector<Literal>& literals, ConstraintType constraint_type, vector<uint32_t>& premise_ids);
  virtual void traceConstraint(Constraint& constraint, ConstraintType constraint_type, vector<uint32_t>& premise_ids);
  virtual void traceConstraint(Constraint& c, ConstraintType constraint_type);
  virtual void release(uint32_t id);
  virtual uint32_t traceIntermediate(vector<Literal>& literals, ConstraintType constraint_type, vector<uint32_t>& premise_ids);
  virtual bool overLimit() const { return stored_bytes > memory_limit_bytes; }
  // Write the cone of the last traced constraint. Returns false on I/O error.
  bool writeProof(FILE* out);
  uint64_t storedBytes() const { return stored_bytes; }

protected:
  struct Node {
    int32_t* data; // literals (as Literal.x), then premise ids
    uint32_t nr_literals;
    uint32_t nr_premises;
    uint32_t references;
    uint8_t type;
    uint8_t bitset; // literals stored as 2 bits per variable (present, sign)
  };
  uint32_t literalWords(const Node& node) const { return node.bitset ? bitset_words : node.nr_literals; }
  template <class F> void forEachLiteral(const Node& node, F f) const;

  template <class LiteralContainer> uint32_t addNode(LiteralContainer& literals, ConstraintType constraint_type, const vector<uint32_t>& premise_ids, bool alive);
  void decrement(uint32_t id);

  QCDCL_solver& solver;
  vector<Node> nodes; // index = id, nodes[0] unused
  uint64_t stored_bytes;
  uint64_t memory_limit_bytes;
  vector<uint32_t> work_stack;
  vector<uint32_t> pending_intermediates; // alive until the constraint that uses them is traced
  void flushIntermediates();
  bool dangling;
  uint32_t bitset_words;
};

}

#endif
