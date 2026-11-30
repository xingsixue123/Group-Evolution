import Pool.P0001.Targets
import Pool.P0294.Statement
set_option pp.notation false
set_option pp.funBinderTypes true
set_option pp.coercions.types true
#print Pool.P0001.MinimaxPolylogAchievable
#print Pool.P0001.MemoryBound
#print Pool.P0001.RegretBound
#print Pool.P0001.Family
#print Pool.P0001.Machine
#print Pool.P0001.Machine.IsHomogeneous
#print Pool.P0001.Machine.memBits
#print Pool.P0001.Machine.expLoss
#print Pool.P0001.Machine.armDist
#print Pool.P0001.Machine.stateDist
#print Pool.P0001.regret
#print Pool.P0001.bestLoss
#print Pool.P0001.cumLoss
#print Pool.P0001.LossSeq
#print PMF.bind
#print PMF
#print Real.logb
#print Fintype.card
#print Bool.toNat
#check (Pool.P0294.main : Pool.P0001.MinimaxPolylogAchievable)
#print axioms Pool.P0294.main
-- Fintype instances are unique, so `Fintype.card M.State` cannot be gamed by the instance field
example (α : Type) : Subsingleton (Fintype α) := inferInstance
