import PrimeFiltration.PeriodRelativeTraceNorm
import QL.P01.Tower.Restriction

namespace PrimeFiltration.OneField

open QL Matrix Module NumberField

variable {F L I J : Type} [Field F] [Field L] [NumberField F] [NumberField L]
  [Algebra F L] [Fintype I] [Fintype J] [IsTotallyReal L]

theorem periodRelativeTraceGram_totPos (β : Basis J F (I → L)) (G : Matrix I I L)
    (pos : TotPos G) : TotPos (periodRelativeTraceGram β G) := by
  let : FiniteDimensional F L := FiniteDimensional.right ℚ F L
  intro v
  rw [periodRelativeTraceGram_map]
  have h := posDef_res β pos v
  have eq : (finrank F L : ℝ)⁻¹ =
      (2 / (finrank F L : ℝ)) * (1/2) := by ring
  rw [eq, ← smul_smul]
  exact h.smul (div_pos two_pos (Nat.cast_pos.2 finrank_pos))

/-- Restrict the lattice without changing the additive module or its
mean metric, using the chosen relative coordinate basis. -/
noncomputable def periodRelativeRestriction (β : Basis J F (I → L))
    (M : HermitianLattice L I) (G : Matrix I I L) (hG : M.metric.Over G) :
    HermitianLattice F J :=
  ⟨resMod β M.carrierModule, fg_resMod β M.finitelyGenerated,
    Metric.ofE (periodRelativeTraceGram β G) (periodRelativeTraceGram_totPos β G hG.totPos)⟩

theorem periodRelativeRestriction_rank (β : Basis J F (I → L))
    (M : HermitianLattice L I) (G : Matrix I I L) (hG : M.metric.Over G) :
    (periodRelativeRestriction β M G hG).rank = finrank F L * M.rank := by
  let : FiniteDimensional F L := FiniteDimensional.right ℚ F L
  change moduleRank (resMod β M.carrierModule) = finrank F L * moduleRank M.carrierModule
  rw [moduleRank, span_resMod, finrank_resSpace, moduleRank]

end PrimeFiltration.OneField
