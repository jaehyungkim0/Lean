import PrimeFiltration.PeriodImprovementPlaneForm
import QL.P01.Data.Input.Degree
import QL.Data.ZModule.Subgroup

namespace PrimeFiltration.OneField

open QL QL.RankTwo Matrix NumberField Module

def periodIntegerGroup (n : ℕ) : Submodule ℤ (Fin n → ℚ) :=
  Submodule.span ℤ (Set.range (1 : Matrix (Fin n) (Fin n) ℚ))

/-- The coefficient module of the line spanned by `(z,1)`.
Both coordinates of `a • (z,1)` must be algebraic integers. -/
noncomputable def writtenPlaneLineCoefficients {n : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (z : Fin n → ℚ) : Submodule ℤ (Fin n → ℚ) :=
  periodIntegerGroup n ⊓
    (periodIntegerGroup n).comap (((periodRegular T z).mulVecLin).restrictScalars ℤ)

theorem writtenPlaneLineCoefficients_poly {Γ : Ctx} {n : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ} {z : ∀ i, Fin (n i) → ℚ}
    (hn : PolyU Γ n) (hT : Poly Γ T) (hz : Poly Γ z) :
    Poly Γ fun i => writtenPlaneLineCoefficients (T i) (z i) := by
  let en := PolyEnum.fin hn
  have zero : Poly Γ fun i => (0 : Fin (n i) → ℚ) := Poly.lam en (Poly.const (0 : ℚ))
  have X : Poly Γ fun i => periodIntegerGroup (n i) :=
    Poly.zspan_range zero (Poly.matrix_one (Poly.const (1 : ℚ)) en)
  have fg (i : Γ.ι) : (periodIntegerGroup (n i)).FG := Submodule.fg_span (Set.finite_range _)
  exact Poly.zinf_comap X X (periodProduct_poly hT.weaken hz.weaken Poly.var) fg fg zero zero

/-- The written squared norm of the line vector at the input shear. -/
def writtenPlaneLineNorm {n : ℕ} (T : Fin n → Fin n → Fin n → ℚ) (q : WrittenShearQuery n)
    (z : Fin n → ℚ) : Fin n → ℚ :=
  q.1 • periodProduct T (z-q.2.1) (z-q.2.1) + q.1⁻¹ • (fun _ => (-1 : ℚ))

theorem writtenPlaneLineNorm_poly {Γ : Ctx} {n : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ} {z : ∀ i, Fin (n i) → ℚ}
    {q : ∀ i, WrittenShearQuery (n i)}
    (hn : PolyU Γ n) (hT : Poly Γ T) (hz : Poly Γ z) (hq : Poly Γ q) :
    Poly Γ fun i => writtenPlaneLineNorm (T i) (q i) (z i) := by
  let en := PolyEnum.fin hn
  have diff : Poly Γ fun i => z i - (q i).2.1 := by
    apply Poly.lam en
    exact (hz.weaken.app Poly.var).rat_sub (hq.snd.fst.weaken.app Poly.var)
  have sq := periodProduct_poly hT diff diff
  apply Poly.lam en
  exact (hq.fst.weaken.rat_mul (sq.weaken.app Poly.var)).rat_add
    ((hq.fst.rat_inv).weaken.rat_mul (Poly.const (-1)))

/-- Exact rational degree test for the line answer with slope `z`. -/
noncomputable def writtenPlaneLineAccept {n : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (q : WrittenShearQuery n) (z : Fin n → ℚ) : Prop :=
  let C := Matrix.of (rankBasis n (writtenPlaneLineCoefficients T z))
  let m := (periodRegular T (writtenPlaneLineNorm T q z)).det
  C.det^2 * m * q.2.2^n < 1

theorem writtenPlaneLineAccept_poly {Γ : Ctx} {n : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {q : ∀ i, WrittenShearQuery (n i)} {z : ∀ i, Fin (n i) → ℚ}
    (hn : PolyU Γ n) (hT : Poly Γ T) (hq : Poly Γ q) (hz : Poly Γ z) :
    Poly Γ fun i => writtenPlaneLineAccept (T i) (q i) (z i) := by
  have C := (writtenPlaneLineCoefficients_poly hn hT hz).rankBasis (PolyEnum.fin hn)
  have det := Poly.det (Poly.const (1 : ℚ)) (Poly.matrix_of C)
  have norm := Poly.det (Poly.const (1 : ℚ)) (periodRegular_poly hT (writtenPlaneLineNorm_poly hn hT hz hq))
  exact (((det.rat_pow (Poly.un_const 2)).rat_mul norm).rat_mul (hq.snd.snd.rat_pow hn)).rat_lt (Poly.const 1)

theorem periodIntegerGroup_mem {n : ℕ} (x : Fin n → ℚ) :
    x ∈ periodIntegerGroup n ↔ ∀ i, (x i).den = 1 := by
  change x ∈ Submodule.span ℤ (Set.range (fun j => (1 : Matrix (Fin n) (Fin n) ℚ) j)) ↔ _
  rw [Submodule.mem_span_range_iff_exists_fun]
  have expand (c : Fin n → ℤ) (i : Fin n) : (∑ j, c j • (1 : Matrix (Fin n) (Fin n) ℚ) j) i =
      (c i : ℚ) := by
    simp [Matrix.one_apply, zsmul_eq_mul, mul_ite]
  constructor
  · rintro ⟨c, hc⟩ i
    rw [← hc, expand]
    exact Rat.den_intCast _
  · intro h
    refine ⟨fun i => (x i).num, ?_⟩
    funext i
    exact (expand _ i).trans (Rat.coe_int_num_of_den_eq_one (h i))

end PrimeFiltration.OneField
