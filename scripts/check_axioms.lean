import Sublevel

/-!
Axiom audit. Every theorem declared in a module of the `Sublevel` library may
depend only on `propext`, `Classical.choice` and `Quot.sound`. The command
fails otherwise, and it fails if it finds no theorem at all. The main results
are also printed one by one.
Run: `scripts/check.sh axioms scripts/check_axioms.lean` after `scripts/build.sh`.
-/

open Lean Elab Command

elab "#audit_axioms" : command => do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut bad : Array (Name × Name) := #[]
  let mut count := 0
  for (n, ci) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let mod := env.header.moduleNames[idx.toNat]!
    if (`Sublevel).isPrefixOf mod && !n.isInternal then
      if ci matches .thmInfo _ then
        count := count + 1
        for a in ← collectAxioms n do
          unless allowed.contains a do bad := bad.push (n, a)
  logInfo m!"audited {count} theorems in Sublevel; forbidden axioms: {bad.size}"
  if count == 0 then throwError "no theorems found"
  unless bad.isEmpty do throwError m!"forbidden axioms: {bad.toList}"

#audit_axioms

#print axioms Sublevel.exists_eps_eq
#print axioms Sublevel.exists_eps_eq_bounded
#print axioms Sublevel.no_positive_minimum
#print axioms Sublevel.exists_stationary_exact
#print axioms Sublevel.exists_periodic_Bn
#print axioms Sublevel.period_upper
#print axioms Sublevel.period_lower
#print axioms Sublevel.uniformity_Bn
#print axioms Sublevel.patience_avg
#print axioms Sublevel.patience_geo
#print axioms Sublevel.patience_stationary
#print axioms Sublevel.finite_search_Bn
#print axioms Sublevel.isEpsEq_perOf_iff
