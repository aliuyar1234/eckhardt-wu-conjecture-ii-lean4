import Lean
import Audit
import GroupAudit

set_option autoImplicit false
set_option warningAsError true

open Lean

/- Examine raw declaration types, including inferred arguments. No pretty-printing
   or unfolding is used to decide whether a constant is from this project. -/
run_cmd do
  let env ← getEnv
  let owner := fun n => (env.getModuleIdxFor? n).map (fun i => env.header.moduleNames[i.toNat]!)
  let here := fun m => (`EW).isPrefixOf m || m == `Audit || m == `GroupAudit
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for t in [`eckhardt_wu_counterexample, `exponential_elementary_shift] do
    let some ci := env.find? t | throwError "missing result {t}"
    unless ci.isTheorem do throwError "{t} is not a theorem"
    let refs := ci.type.getUsedConstants
    for n in refs do
      let some m := owner n | throwError "unknown origin of {n} in {t}"
      if here m then throwError "project constant {n} from {m} in the type of {t}"
    let axs ← collectAxioms t
    unless axs.all allowed.contains && allowed.all axs.contains do
      throwError "unexpected axioms in {t}: {axs}"
    logInfo m!"{t}: checked {refs.size} type constants, project origins 0, axioms {axs}."
  let mut count : Nat := 0
  for m in env.header.moduleNames, md in env.header.moduleData do
    if here m then
      for n in md.constNames, ci in md.constants do
        count := count + 1
        if (Compiler.getImplementedBy? env n).isSome then throwError "compiled override for {n}"
        if ci.isUnsafe || ci.isPartial then throwError "non-total declaration {n} in {m}"
        if ci.type.hasSorry || ci.value?.any (·.hasSorry) then throwError "incomplete declaration {n}"
        if let .axiomInfo _ := ci then throwError "extra assumption {n}"
  logInfo m!"Project declarations checked for totality, overrides, proof holes and assumptions: {count}."
