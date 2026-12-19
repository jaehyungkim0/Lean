import Lake
open Lake DSL

package linnikPort where
  moreLeanArgs := #["--tstack=400000"]
  leanOptions := #[
    ⟨`autoImplicit, false⟩, ⟨`relaxedAutoImplicit, false⟩,
    ⟨`maxSynthPendingDepth, 3⟩, ⟨`maxHeartbeats, 4000000⟩]

require mathlib from git "https://github.com/leanprover-community/mathlib4" @ "d13f23b723b8a846827a245b89c10fc7d3f11612"

target prepareSources pkg : Unit := do
  Job.async do
    proc { cmd := "python3", args := #["prepare.py"], cwd := some pkg.dir }

lean_lib LinnikProof where
  srcDir := ".lake/src"
  roots := #[`Formalism, `Development]
  globs := #[.submodules `Formalism, .submodules `Development]
  needs := #[prepareSources]
