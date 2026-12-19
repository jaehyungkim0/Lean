import Lean.Replay
import Lean.Util.FoldConsts
import Lean.CoreM

open Lean

/-! Replay all main theorem proof closures in a fresh kernel environment.
The additional inductive declarations let the kernel reconstruct and
verify constructors and recursors as it does in the stock replay tool. -/

private def structuralDependencies : ConstantInfo → List Name
  | .inductInfo info => info.all ++ info.ctors
  | .ctorInfo info => [info.induct]
  | .recInfo info => info.all
  | .quotInfo _ => [`Eq]
  | _ => []

private def declarationClosure (env : Environment) (roots : List Name) :
    IO (Std.HashMap Name ConstantInfo) := do
  let mut todo := roots
  let mut selected : Std.HashMap Name ConstantInfo := {}
  while let n :: rest := todo do
    todo := rest
    if selected.contains n then
      continue
    let some info := env.find? n
      | throw (IO.userError s!"Missing declaration {n} in replay closure")
    selected := selected.insert n info
    todo := structuralDependencies info ++ info.getUsedConstantsAsSet.toList ++ todo
  return selected

unsafe def main : IO Unit := do
  initSearchPath (← findSysroot)
  let targets : List Name := [
    `SubexponentialFiltration.subexpRLWE_theorem1,
    `SubexponentialFiltration.subexpRLWE_theorem1_pow2,
    `SubexponentialFiltration.subexpRLWE_theorem1_full,
    `SubexponentialFiltration.subexpRLWE_theorem1_subfield,
    `SubexponentialFiltration.exactCanonicalFiltration,
    `SubexponentialFiltration.theorem3_formRoutine,
    `SubexponentialFiltration.proposition1_gainStep,
    `SubexponentialFiltration.proposition2_packedPlaneOracle,
    `SubexponentialFiltration.proposition2_fullPlaneOracle,
    `SubexponentialFiltration.exists_specifiedBasis,
    `SubexponentialFiltration.lemma1_errorEnergy,
    `SubexponentialFiltration.lemma12_separation
  ]
  Lean.withImportModules #[{module := `SubexponentialFiltration.MainRLWETheorem}] {} fun env => do
    let proofClosure ← declarationClosure env targets
    let out ← IO.getStdout
    out.putStrLn s!"Replaying {targets.length} main theorems ({proofClosure.size} declarations total)."
    out.flush
    let checked ← (← mkEmptyEnvironment).toKernelEnv.replay proofClosure
    for name in targets do
      match checked.find? name with
      | some (.thmInfo _) => out.putStrLn s!"Kernel accepted {name}."
      | _ => throw (IO.userError s!"The kernel did not register theorem {name}")
