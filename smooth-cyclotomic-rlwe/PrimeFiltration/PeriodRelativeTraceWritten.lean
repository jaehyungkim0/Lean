import PrimeFiltration.PeriodRelativeGreedyWritten
import PrimeFiltration.PeriodCodifferent
import PrimeFiltration.PeriodLineSamplerWrite

namespace PrimeFiltration.OneField

open QL Matrix Module NumberField
open PrimeFiltration.RankOne
open scoped PRing

/-- Apply the normalized relative trace by pairing with the lower normalized
trace-dual basis, included in the upper field. -/
def periodRelativeTraceWrite {n m : ℕ} (T : Fin m → Fin m → Fin m → ℚ)
    (E : Matrix (Fin m) (Fin n) ℚ) (D : Matrix (Fin n) (Fin n) ℚ)
    (x : Fin m → ℚ) : Fin n → ℚ :=
  fun i => periodNormalizedTrace T (periodProduct T (E *ᵥ D i) x)

theorem periodRelativeTraceWrite_poly {Γ : Ctx} {n m : Γ.ι → ℕ}
    {T : ∀ i, Fin (m i) → Fin (m i) → Fin (m i) → ℚ}
    {E : ∀ i, Matrix (Fin (m i)) (Fin (n i)) ℚ} {D : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℚ}
    {x : ∀ i, Fin (m i) → ℚ} (hn : PolyU Γ n) (hm : PolyU Γ m)
    (hT : Poly Γ T) (hE : Poly Γ E) (hD : Poly Γ D) (hx : Poly Γ x) :
    Poly Γ fun i => periodRelativeTraceWrite (T i) (E i) (D i) (x i) := by
  apply Poly.lam (PolyEnum.fin hn)
  exact periodNormalizedTrace_poly hm.toPoly.weaken hT.weaken
    (periodProduct_poly hT.weaken (Poly.mulVec (Poly.const (1 : ℚ)) hE.weaken
      (hD.weaken.app Poly.var)) hx.weaken)

variable {p n m : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K}
    {F L : IntermediateField ℚ K} {α : Basis (Fin n) ℚ F} {β : Basis (Fin m) ℚ L}
    {A : Fin n → Finset (ZMod p)} {B : Fin m → Finset (ZMod p)}

theorem periodInclusionMatrix_mulVec (hz : IsPrimitiveRoot ζ p) (h : F ≤ L)
    (hA : IsPeriodPresentation ζ F α A) (hB : IsPeriodPresentation ζ L β B)
    (sB : ∀ i, (B i).card = finrank L K) (x : Fin n → ℚ) :
    let E := periodInclusionMatrix p (fun k => (A k).image ZMod.val) (fun k => (B k).image ZMod.val)
    β.equivFun.symm (E *ᵥ x) = IntermediateField.inclusion h (α.equivFun.symm x) := by
  intro E
  apply β.equivFun.injective
  rw [LinearEquiv.apply_symm_apply]
  have res : IntermediateField.inclusion h (α.equivFun.symm x) =
      ∑ j, x j • IntermediateField.inclusion h (α j) := by
    rw [Basis.equivFun_symm_apply, map_sum]
    apply Finset.sum_congr rfl
    intro j _
    exact map_smul (IntermediateField.inclusion h).toLinearMap _ _
  rw [res, map_sum]
  funext i
  simp only [mulVec, dotProduct, Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro j _
  change E i j * x j = x j * β.repr (IntermediateField.inclusion h (α j)) i
  rw [show E i j = β.repr (IntermediateField.inclusion h (α j)) i from
    periodInclusionMatrix_entry hz h hA hB sB i j, mul_comm]

/-- The written relative trace is exactly normalized relative field trace,
in the stated presentations. -/
theorem periodRelativeTraceWrite_spec (hz : IsPrimitiveRoot ζ p) (h : F ≤ L)
    (hA : IsPeriodPresentation ζ F α A) (hB : IsPeriodPresentation ζ L β B)
    (sA : ∀ i, (A i).card = finrank F K) (sB : ∀ i, (B i).card = finrank L K)
    (x : Fin m → ℚ) :
    letI : Algebra F L := (IntermediateField.inclusion h).toRingHom.toAlgebra
    let T := periodMultiplicationTable p (fun k => (B k).image ZMod.val)
    let E := periodInclusionMatrix p (fun k => (A k).image ZMod.val) (fun k => (B k).image ZMod.val)
    α.equivFun.symm (periodRelativeTraceWrite T E (periodSharpRows p n (writeCells A)) x) =
      (finrank F L : F)⁻¹ * Algebra.trace F L (β.equivFun.symm x) := by
  intro T E
  let : Algebra F L := (IntermediateField.inclusion h).toRingHom.toAlgebra
  let : IsScalarTower ℚ F L := IsScalarTower.of_algHom (IntermediateField.inclusion h)
  let : FiniteDimensional F L := FiniteDimensional.right ℚ F L
  let y := β.equivFun.symm x
  apply α.equivFun.injective
  rw [LinearEquiv.apply_symm_apply]
  funext i
  unfold periodRelativeTraceWrite
  rw [periodNormalizedTrace_eq hz hB sB, decode_periodProduct hz hB sB,
    periodInclusionMatrix_mulVec hz h hA hB sB, periodSharpRows_eq hz hA sA]
  change tr ((algebraMap F L ((n : ℚ) • α.traceDual i)) * y) =
    α.repr ((finrank F L : F)⁻¹ * Algebra.trace F L y) i
  have rhs := α.traceDual.traceDual_repr_apply
    ((finrank F L : F)⁻¹ * Algebra.trace F L y) i
  rw [α.traceDual_traceDual, Algebra.traceForm_apply] at rhs
  rw [rhs]
  have nF : finrank ℚ F = n := by rw [finrank_eq_card_basis α, Fintype.card_fin]
  have d0 : (finrank F L : ℚ) ≠ 0 := Nat.cast_ne_zero.2 finrank_pos.ne'
  have n0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (nF ▸ (finrank_pos (R := ℚ) (M := F)).ne')
  rw [QL.tr_apply, ← finrank_mul_finrank ℚ F L, nF, Nat.cast_mul, ← Algebra.trace_trace (S := F) (T := L)]
  have move : Algebra.trace F L ((algebraMap F L ((n : ℚ) • α.traceDual i)) * y) =
      (n : ℚ) • (Algebra.trace F L y * α.traceDual i) := by
    rw [← Algebra.smul_def, map_smul, smul_assoc, Algebra.smul_def (α.traceDual i), mul_comm]
    rfl
  rw [move, map_smul, smul_eq_mul]
  have sc : (finrank F L : F)⁻¹ * Algebra.trace F L y * α.traceDual i =
      (finrank F L : ℚ)⁻¹ • (Algebra.trace F L y * α.traceDual i) := by
    rw [Algebra.smul_def, map_inv₀, map_natCast, mul_assoc]
  rw [sc, map_smul, smul_eq_mul]
  field_simp

end PrimeFiltration.OneField
