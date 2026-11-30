#ifndef tracer_hh
#define tracer_hh

#include "constraint.hh"
#include "solver_types.hh"

namespace Qute {

class Tracer {

public:
  virtual ~Tracer() {}
  virtual void notifyStart() = 0;
  virtual void traceConstraint(vector<Literal>& literals, ConstraintType constraint_type, vector<uint32_t>& premise_ids) = 0;
  virtual void traceConstraint(Constraint& constraint, ConstraintType constraint_type, vector<uint32_t>& premise_ids) = 0;
  virtual void traceConstraint(Constraint& constraint, ConstraintType constraint_type) = 0;
  // Called when a learnt constraint with this id leaves the database.
  virtual void release(uint32_t id) {}
  virtual bool overLimit() const { return false; }
  // Records an intermediate resolvent of a conflict analysis (not in the database) and returns its trace id.
  // Needed when a reduction happens in the middle of a premise chain (qrp2rup reduces only at chain ends).
  virtual uint32_t traceIntermediate(vector<Literal>& literals, ConstraintType constraint_type, vector<uint32_t>& premise_ids) = 0;

};

}

#endif