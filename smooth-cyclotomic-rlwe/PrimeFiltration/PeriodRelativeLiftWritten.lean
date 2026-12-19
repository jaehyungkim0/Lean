import PrimeFiltration.PeriodRelativePlaneCoordinates
import PrimeFiltration.PeriodRelativeLiftForm
import PrimeFiltration.PeriodRelativeTraceWritten

namespace PrimeFiltration.OneField

open QL Matrix Module NumberField

/-- Exact bilinear evaluation in written field coordinates. -/
def periodWrittenBilinear {n δ : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (H : Matrix (Fin δ) (Fin δ) (Fin n → ℚ))
    (x y : Fin δ → Fin n → ℚ) : Fin n → ℚ :=
  ∑ i, ∑ j, periodProduct T (x i) (periodProduct T (H i j) (y j))

/-- A cleared absolute trace-dual row is the corresponding period plus
the constant vector scaled by the cell size. -/
def periodClearedDualRow {n : ℕ} (counts : Fin n → ℕ) (i : Fin n) : Fin n → ℚ :=
  (Pi.single i (1 : ℚ) : Fin n → ℚ) + fun _ => (counts i : ℚ)

/-- Compute the doubled integral lift from a child form in restriction
coordinates. No real places occur in the computation. -/
def periodRelativeLiftWritten {n m d : ℕ}
    (T : Fin m → Fin m → Fin m → ℚ) (U : Fin n → Fin n → Fin n → ℚ)
    (E : Matrix (Fin m) (Fin n) ℚ) (P : Matrix (Fin (d*n)) (Fin m) ℚ)
    (counts : Fin m → ℕ) (H : Matrix (Fin (2*d)) (Fin (2*d)) (Fin n → ℚ)) :
    Matrix (Fin 2) (Fin 2) (Fin m → ℚ) :=
  Matrix.of fun a c => (2 : ℚ) • ∑ i, ∑ j,
    let x := periodRelativePlaneWrite P (Pi.single a (periodClearedDualRow counts i))
    let y := periodRelativePlaneWrite P (Pi.single c (periodClearedDualRow counts j))
    periodProduct T (Pi.single i 1) (periodProduct T (Pi.single j 1)
      (E *ᵥ periodWrittenBilinear U H x y))

variable {p n m d δ : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K}
    {F L : IntermediateField ℚ K} {α : Basis (Fin n) ℚ F} {β : Basis (Fin m) ℚ L}
    {A : Fin n → Finset (ZMod p)} {B : Fin m → Finset (ZMod p)}

private theorem periodBasisCoordinate_single {k : ℕ} {E : Type} [Field E] [Algebra ℚ E]
    (θ : Basis (Fin k) ℚ E) (i : Fin k) :
    θ.equivFun.symm (Pi.single i (1 : ℚ)) = θ i := by
  rw [Basis.equivFun_symm_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ ne
    simp [Pi.single_eq_of_ne ne]
  · simp

theorem periodWrittenBilinear_spec (hz : IsPrimitiveRoot ζ p)
    (hA : IsPeriodPresentation ζ F α A) (sA : ∀ i, (A i).card = finrank F K)
    (H : Matrix (Fin δ) (Fin δ) (Fin n → ℚ)) (x y : Fin δ → Fin n → ℚ) :
    let T := periodMultiplicationTable p (fun k => (A k).image ZMod.val)
    α.equivFun.symm (periodWrittenBilinear T H x y) =
      (fun i => α.equivFun.symm (x i)) ⬝ᵥ H.map α.equivFun.symm *ᵥ (fun i => α.equivFun.symm (y i)) := by
  intro T
  unfold periodWrittenBilinear
  dsimp only [T]
  simp_rw [map_sum, decode_periodProduct hz hA sA]
  simp only [dotProduct, mulVec, Matrix.map_apply, Finset.mul_sum]

theorem periodClearedDualRow_spec (hz : IsPrimitiveRoot ζ p)
    (hB : IsPeriodPresentation ζ L β B) (sB : ∀ i, (B i).card = finrank L K) (i : Fin m) :
    β.equivFun.symm (periodClearedDualRow (fun j => (B j).card) i) = (p : L) * β.traceDual i := by
  have constant (q : ℚ) : β.equivFun.symm (fun _ => q) = -(q : L) := by
    have form : (fun _ : Fin m => q) = (-q) • (fun _ => (-1 : ℚ)) := by
      funext j
      simp [Pi.smul_apply, smul_eq_mul]
    rw [form,map_smul,decode_periodOne hz hB,Rat.smul_def,Rat.cast_neg,mul_one]
  unfold periodClearedDualRow
  rw [map_add, periodBasisCoordinate_single, constant, presentedPeriodDual hz hB sB]
  change β i + -(((B i).card : ℚ) : L) = _
  rw [sB i, Rat.cast_natCast, sub_eq_add_neg]

/-- The written calculation evaluates the true doubled trace-dual lift. -/
theorem periodRelativeLiftWritten_spec (hz : IsPrimitiveRoot ζ p) (incl : F ≤ L)
    (hA : IsPeriodPresentation ζ F α A) (hB : IsPeriodPresentation ζ L β B)
    (sA : ∀ i, (A i).card = finrank F K) (sB : ∀ i, (B i).card = finrank L K)
    (ids : Fin d → Fin m) (H : Matrix (Fin (2*d)) (Fin (2*d)) (Fin n → ℚ)) :
    letI : Algebra F L := (IntermediateField.inclusion incl).toRingHom.toAlgebra
    ∀ (b : Basis (Fin d) F L), (∀ j, b j = β (ids j)) →
    let T := periodMultiplicationTable p (fun k => (B k).image ZMod.val)
    let U := periodMultiplicationTable p (fun k => (A k).image ZMod.val)
    let E := periodInclusionMatrix p (fun k => (A k).image ZMod.val) (fun k => (B k).image ZMod.val)
    let P := periodRelativeFrameInv (periodRelativeBlocks T E) ids
    (periodRelativeLiftWritten T U E P (fun i => (B i).card) H).map β.equivFun.symm =
      (2 : L) • periodRelativeLiftForm (periodRelativePlaneBasis b) β p (H.map α.equivFun.symm) := by
  intro b idSpec T U E P
  let : Algebra F L := (IntermediateField.inclusion incl).toRingHom.toAlgebra
  let : IsScalarTower ℚ F L := IsScalarTower.of_algHom (IntermediateField.inclusion incl)
  have rowSpec (j : Fin m) (a : Fin n) :
      β.equivFun.symm (periodRelativeBlocks T E (finProdFinEquiv (j,a))) = (α a) • β j := by
    rw [Algebra.smul_def]
    exact periodRelativeBlocks_spec hz incl hA hB sB j a
  have coord (a : Fin 2) (i : Fin m) :
      (fun j => α.equivFun.symm (periodRelativePlaneWrite P
        (Pi.single a (periodClearedDualRow (fun j => (B j).card) i)) j)) =
      (periodRelativePlaneBasis b).equivFun (((p : L) * β.traceDual i) • Pi.single a 1) := by
    rw [periodRelativePlaneWrite_spec α β b (periodRelativeBlocks T E) ids idSpec rowSpec]
    congr 1
    funext j
    rcases eq_or_ne j a with rfl | ne
    · simp only [Pi.single_eq_same, Pi.smul_apply, smul_eq_mul,mul_one]
      exact periodClearedDualRow_spec hz hB sB i
    · simp [Pi.single_eq_of_ne ne, Pi.smul_apply]
  ext a c
  simp only [periodRelativeLiftWritten, periodRelativeLiftForm, Matrix.map_apply, Matrix.of_apply,
    Matrix.smul_apply, map_smul, Rat.smul_def, Rat.cast_ofNat, smul_eq_mul, periodRelativeLiftValue]
  dsimp only [T, U, E]
  simp_rw [map_sum, decode_periodProduct hz hB sB, periodBasisCoordinate_single,
    periodInclusionMatrix_mulVec hz incl hA hB sB, periodWrittenBilinear_spec hz hA sA, coord]
  apply congrArg (fun z : L => ((2 * z : L) : K))
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_assoc]
  rfl

end PrimeFiltration.OneField
