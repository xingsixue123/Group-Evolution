import Pool.P0294.Statement

/-!
# audit3: does the one-level machine `machF` (and what it is built from) pick anything by choice?

Walks the definitional closure of a root definition, following only constants in the `Pool` namespace that are
definitions (`defnInfo`, i.e. data, not theorems), and reports every direct use of a witness-choice primitive
(`Classical.choose`, `Classical.epsilon`, `Exists.choose`, `Nonempty.some`, `Set.Nonempty.some`,
`Classical.arbitrary`, `Classical.indefiniteDescription`, `Fintype.equivOfCardEq`, `Classical.choice` used directly).
Classical *decidability* (`Classical.propDecidable`, `Classical.dec*`) is reported separately: it does not pick a
witness (the value of an `if` is determined), it only makes the definition non-executable.
-/

open Lean Meta Elab Command

def witnessChoice : List Name :=
  [``Classical.choose, ``Classical.epsilon, ``Exists.choose, ``Nonempty.some, ``Set.Nonempty.some,
   ``Classical.arbitrary, ``Classical.indefiniteDescription, ``Fintype.equivOfCardEq, ``Classical.choice,
   ``Classical.indefiniteDescription]

def classicalDec : List Name :=
  [``Classical.propDecidable, ``Classical.dec, ``Classical.decEq, ``Classical.decPred, ``Classical.decRel,
   ``Classical.typeDecidableEq, ``Classical.typeDecidable]

def isPool (n : Name) : Bool := n.getRoot == `Pool

def scan (root : Name) : CoreM (Nat × Array (Name × Name) × Array (Name × Name)) := do
  let env ← getEnv
  let mut visited : NameSet := {}
  let mut stack : Array Name := #[root]
  let mut hits : Array (Name × Name) := #[]
  let mut dec : Array (Name × Name) := #[]
  let mut ndefs := 0
  while stack.size > 0 do
    let c := stack.back!
    stack := stack.pop
    if visited.contains c then continue
    visited := visited.insert c
    match env.find? c with
    | some (.defnInfo d) =>
      ndefs := ndefs + 1
      let used := d.value.getUsedConstants ++ d.type.getUsedConstants
      for u in used do
        if witnessChoice.contains u then hits := hits.push (c, u)
        if classicalDec.contains u then dec := dec.push (c, u)
        if isPool u && !visited.contains u then stack := stack.push u
    | some (.opaqueInfo d) =>
      ndefs := ndefs + 1
      for u in d.value.getUsedConstants do
        if witnessChoice.contains u then hits := hits.push (c, u)
        if isPool u && !visited.contains u then stack := stack.push u
    | some (.ctorInfo _) | some (.inductInfo _) | some (.recInfo _) | some (.thmInfo _)
    | some (.axiomInfo _) | some (.quotInfo _) | none => pure ()
  return (ndefs, hits, dec)

elab "#choiceScan " id:ident : command => do
  let root := id.getId
  let (nd, hits, dec) ← liftCoreM (scan root)
  logInfo m!"root {root}: {nd} Pool definitions in the definitional closure"
  logInfo m!"witness-choice uses ({hits.size}): {hits.toList}"
  let decDefs := (dec.map (·.1)).toList.eraseDups
  logInfo m!"classical-decidability uses in {decDefs.length} definitions"

#choiceScan Pool.P0284.machF
#choiceScan Pool.P0284.famM
#choiceScan Pool.P0201.mach
#choiceScan Pool.P0050.CoinAlg.toMachine
