import PrimeFiltration.SmoothDegreeHermitian
import PrimeFiltration.SmoothDegreePresentation
import PrimeFiltration.SmoothTotientHermitianFieldData

namespace PrimeFiltration

open NumberField Module

set_option maxHeartbeats 2400000 in
/-- The real field actually computed by Hermitian preprocessing has degree
dividing the original field degree. -/
theorem hermitianFieldData_degree_dvd {m M : ℕ} [NeZero m] [NeZero M]
    (div : m ∣ M) (four : 4 ∣ M)
    {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {m} ℚ K]
    {ζ : K} (root : IsPrimitiveRoot ζ m) (gs : List (ZMod m)ˣ) :
    writtenFieldDegree M (hermitianFieldData m M (gs.map fun g => g.val.val)).2 ∣
      finrank ℚ (cyclotomicFixedField K gs) := by
  let Ω := CyclotomicField M ℚ
  let ξ := IsCyclotomicExtension.zeta M ℚ Ω
  have top : IsPrimitiveRoot ξ M := IsCyclotomicExtension.zeta_spec M ℚ Ω
  obtain ⟨f,hs,rs,_,lists,field,cm,real⟩ := hermitianFieldData_spec div four root top gs
  rw [← congrArg Prod.snd lists, writtenFieldDegree_eq top, real]
  let L := cyclotomicFixedField Ω hs
  let : IsCMField L := cm
  let embed := L.val.comp (IsScalarTower.toAlgHom ℚ (maximalRealSubfield L) L)
  have deg := embed.equivFieldRange.toLinearEquiv.finrank_eq
  change finrank ℚ embed.fieldRange ∣ _
  rw [← deg]
  let F := cyclotomicFixedField K gs
  have eqF := (F.equivMap f).toLinearEquiv.finrank_eq
  rw [eqF]
  have pos : M/4 ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (NeZero.pos M) four) (by decide)).ne'
  have prim : IsPrimitiveRoot (ξ^(M/4)) 4 := by
    have h : M = 4*(M/4) := (Nat.mul_div_cancel' four).symm
    have prim := top.pow_of_dvd pos (show M/4 ∣ M from ⟨4,by rw [mul_comm]; exact h⟩)
    rwa [show M / (M / 4) = 4 from by nth_rw 1 [h]; exact Nat.mul_div_cancel _ (Nat.pos_of_ne_zero pos)] at prim
  let : IsAbelianGalois ℚ Ω := IsCyclotomicExtension.isAbelianGalois {M} ℚ Ω
  have ext := cyclotomic_adjoin_fourth_root (F.map f) prim
  change finrank ℚ (maximalRealSubfield (cyclotomicFixedField Ω hs)) ∣ finrank ℚ (F.map f)
  rw [field]
  let : IsCMField (IntermediateField.adjoin (F.map f) {ξ^(M/4)}) := ext.1
  change finrank ℚ (maximalRealSubfield (IntermediateField.adjoin (F.map f) {ξ^(M/4)})) ∣ finrank ℚ (F.map f)
  exact cmReal_degree_dvd ext.2.1

end PrimeFiltration
