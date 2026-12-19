import PrimeFiltration.PeriodTraceGram
import QL.P01.Form.Integral

namespace PrimeFiltration.OneField
open QL QL.Descent Module NumberField Matrix Finset
open scoped MatrixOrder

/-- The two rational semidefiniteness tests for `±B ≤ cap`. -/
def periodAbsLe {n r : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (B cap : Matrix (Fin r) (Fin r) (Fin n → ℚ)) : Prop :=
  (periodTraceGram T (cap - B)).PosSemidef ∧ (periodTraceGram T (cap + B)).PosSemidef

theorem periodAbsLe_poly {Γ : Ctx} {n r : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {B cap : ∀ i, Matrix (Fin (r i)) (Fin (r i)) (Fin (n i) → ℚ)}
    (hT : Poly Γ T) (hB : Poly Γ B) (hcap : Poly Γ cap) :
    Poly Γ fun i => periodAbsLe (T i) (B i) (cap i) := by
  have hr := hB.enum_of_fun
  have hn := hT.enum_of_fun
  have minus : Poly Γ fun i => cap i - B i := by
    apply Poly.lam hr
    apply Poly.lam hr.weaken
    apply Poly.lam hn.weaken.weaken
    simp only [Matrix.sub_apply, Pi.sub_apply]
    poly
  have plus : Poly Γ fun i => cap i + B i := by
    apply Poly.lam hr
    apply Poly.lam hr.weaken
    apply Poly.lam hn.weaken.weaken
    simp only [Matrix.add_apply, Pi.add_apply]
    poly
  exact ((periodTraceGram_poly hT minus).posSemidef).and' (periodTraceGram_poly hT plus).posSemidef

/-- The exact empirical covariance in rationals, using the period product
table. The inverse of the sample count is a rational scalar. -/
def periodMeanSq {n r s : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (rows : Fin s → Fin r → Fin n → ℚ) : Matrix (Fin r) (Fin r) (Fin n → ℚ) :=
  of fun j k a => (s : ℚ)⁻¹ * ∑ l, periodProduct T (rows l j) (rows l k) a

theorem periodMeanSq_poly {Γ : Ctx} {n r s : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {rows : ∀ i, Fin (s i) → Fin (r i) → Fin (n i) → ℚ}
    (hn : PolyEnum Γ fun i => Fin (n i)) (hr : PolyEnum Γ fun i => Fin (r i))
    (hs : PolyU Γ s) (hT : Poly Γ T) (hf : Poly Γ rows) :
    Poly Γ fun i => periodMeanSq (T i) (rows i) := by
  apply Poly.lam hr
  apply Poly.lam hr.weaken
  apply Poly.lam hn.weaken.weaken
  let Δ := ((Γ.all fun i => Fin (r i)).all fun u => Fin (r u.1)).all fun u => Fin (n u.1.1)
  simp only [periodMeanSq, Matrix.of_apply]
  have j : Poly Δ fun u => u.1.1.2.1 := Poly.var.weaken.weaken
  have k : Poly Δ fun u => u.1.2.1 := Poly.var.weaken
  have a : Poly Δ fun u => u.2.1 := Poly.var
  have hSum : Poly Δ fun u => ∑ l : Fin (s u.1.1.1),
      periodProduct (T u.1.1.1) (rows u.1.1.1 l u.1.1.2.1) (rows u.1.1.1 l u.1.2.1) u.2.1 := by
    apply Poly.finset_sum (Poly.const (1 : ℚ)) (Poly.finset_univ (PolyEnum.fin hs.weaken.weaken.weaken))
    let Δ' := Δ.ext (fun u => Fin (s u.1.1.1)) fun _ l => l ∈ Finset.univ
    have l : Poly Δ' fun v => v.2.1 := Poly.var
    have row := hf.weaken.weaken.weaken.weaken.app l
    exact (periodProduct_poly hT.weaken.weaken.weaken.weaken (row.app j.weaken) (row.app k.weaken)).app a.weaken
  exact hs.toPoly.weaken.weaken.weaken.rat_natCast.rat_inv.rat_mul hSum

variable {p n r : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ F} {A : Fin n → Finset (ZMod p)}

theorem periodAbsLe_iff (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ F θ A)
    (size : ∀ i, (A i).card = finrank F K)
    (realField : ∀ w : F →+* ℂ, ∃ v : F →+* ℝ, w = Complex.ofRealHom.comp v)
    (B cap : Matrix (Fin r) (Fin r) (Fin n → ℚ)) :
    let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
    periodAbsLe T B cap ↔ AbsLe (B.map θ.equivFun.symm) (cap.map θ.equivFun.symm) := by
  let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
  change periodAbsLe T B cap ↔ _
  unfold periodAbsLe AbsLe TotLe
  have check (x : Matrix (Fin r) (Fin r) (Fin n → ℚ)) :
      (periodTraceGram T x).PosSemidef ↔ ∀ v : Place F, ((x.map θ.equivFun.symm).map v).PosSemidef :=
    periodTraceGram_psd hz pres size realField x
  rw [check (cap - B), check (cap + B)]
  have minus (v : Place F) :
      ((cap - B).map θ.equivFun.symm).map v =
        (cap.map θ.equivFun.symm).map v - (B.map θ.equivFun.symm).map v := by
    ext i j
    simp only [Matrix.map_apply, Matrix.sub_apply, map_sub]
  have plus (v : Place F) :
      ((cap + B).map θ.equivFun.symm).map v =
        (cap.map θ.equivFun.symm).map v - (-(B.map θ.equivFun.symm)).map v := by
    ext i j
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, map_add,
      map_neg, sub_neg_eq_add]
  simp only [minus, plus, Matrix.le_iff]

/-- The written covariance decodes to the actual field covariance. -/
theorem periodMeanSq_eq {s : ℕ} (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ F θ A)
    (size : ∀ i, (A i).card = finrank F K) (rows : Fin s → Fin r → Fin n → ℚ) :
    let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
    (periodMeanSq T rows).map θ.equivFun.symm =
      (s : F)⁻¹ • ∑ l, sqf (fun j => θ.equivFun.symm (rows l j)) := by
  let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
  apply Matrix.ext
  intro j k
  change θ.equivFun.symm (periodMeanSq T rows j k) = _
  have eq : periodMeanSq T rows j k = (s : ℚ)⁻¹ •
      ∑ l, periodProduct T (rows l j) (rows l k) := by
    funext a
    simp [periodMeanSq, Pi.smul_apply]
  rw [eq, map_smul, map_sum]
  simp only [Algebra.smul_def, map_inv₀, map_natCast, Matrix.smul_apply,
    Matrix.sum_apply, sqf, vecMulVec_apply]
  congr 1
  exact Finset.sum_congr rfl fun l _ => decode_periodProduct hz pres size (rows l j) (rows l k)

end PrimeFiltration.OneField
