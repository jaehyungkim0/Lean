import PrimeFiltration.PeriodModificationFrameMap
import PrimeFiltration.PeriodModificationRecode
import QL.Lattice.Hermitian.Degree.Transport

namespace PrimeFiltration.OneField

open QL QL.P01 Matrix Module NumberField
open scoped Pointwise

section Isometry

variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {δ : ℕ}

/-- A full decoded frame transports every saturated subgroup and its degree. -/
theorem periodFrame_degreeIso (U : HermitianLattice F (Fin δ))
    {B : Matrix (Fin δ) (Fin δ) F} (hB : Function.Injective B.mulVec) :
    ∃ iso : Degree.Iso (U.pull B hB).degree U.degree,
      ∀ W, (iso W).1 = imageUnder B W.1 := by
  have surj := Matrix.mulVec_surjective_iff_isUnit.2 (Matrix.mulVec_injective_iff_isUnit.1 hB)
  apply (U.pull B hB).exists_iso_of_isometry (M' := U) (A := B)
  · rw [U.imageUnder_pull hB, LinearMap.range_eq_top.2 surj]
    exact inf_top_eq _
  · intro w z _
    exact (U.metric.squaredNormAt_pullBack B hB w z).symm

omit [IsTotallyReal F] in
/-- Saturation back in the original lattice can be computed by testing
membership after multiplication by a single integer in the residue prime. -/
theorem periodModification_saturation_mem (U : HermitianLattice F (Fin δ))
    {q : Ideal (𝓞 F)} {S : Submodule (𝓞 F ⧸ q) (U.Residue q)} (m : ℕ)
    (hm : m ≠ 0) (hq : (m : 𝓞 F) ∈ q) (W : (U.modif q S).Saturated) (x : Fin δ → F) :
    x ∈ (U.saturationOf W.1).1 ↔ x ∈ U.carrierModule ∧ (m : 𝓞 F) • x ∈ W.1 := by
  let Y := U.modif q S
  let V := Submodule.span F (W.1 : Set (Fin δ → F))
  have eqW : Y.carrierModule ⊓ V.restrictScalars (𝓞 F) = W.1 :=
    (congrArg Subtype.val (HermitianLattice.Saturated.saturatedCut_span W))
  have e : (U.saturationOf W.1).1 = U.carrierModule ⊓ V.restrictScalars (𝓞 F) := rfl
  rw [e, Submodule.mem_inf]
  refine and_congr_right fun hx => ?_
  have y : (m : 𝓞 F) • x ∈ Y.carrierModule :=
    Residue.smul_le_preimage (Submodule.smul_mem_smul hq hx)
  have asF : (m : 𝓞 F) • x = (m : F) • x := by
    rw [← algebraMap_smul F (m : 𝓞 F), map_natCast]
  have nz : (m : F) ≠ 0 := Nat.cast_ne_zero.2 hm
  constructor
  · intro h
    rw [← eqW, Submodule.mem_inf]
    exact ⟨y, asF ▸ V.smul_mem (m : F) h⟩
  · intro h
    rw [← eqW, Submodule.mem_inf] at h
    exact (V.smul_mem_iff nz).1 (asF ▸ h.2)

end Isometry

end PrimeFiltration.OneField
