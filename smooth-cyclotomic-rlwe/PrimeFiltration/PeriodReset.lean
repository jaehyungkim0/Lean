import PrimeFiltration.OneField
import PrimeFiltration.Shear

/-! Rounding the entries of the majorizing metric in Construction 17.15. -/

namespace PrimeFiltration.OneField

open QL QL.P01 Matrix Module Finset
open scoped BigOperators

variable {p n : ℕ} [hp : Fact p.Prime] {K : Type} [Field K] [NumberField K]
  [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
  {θ : Basis (Fin n) ℚ F} {A : Fin n → Finset (ZMod p)}

/-- The sum of absolute values in one row of the true period embedding matrix
is bounded by the conductor. This uses disjointness of the input cells. -/
theorem periodRowBound (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ F θ A)
    (v : Place F) : ∑ j, |v (θ j)| ≤ (p : ℝ) := by
  classical
  let _ : Algebra F ℂ := (Complex.ofRealHom.comp v).toAlgebra
  let σ : K →ₐ[F] ℂ := IsAlgClosed.lift
  have unit : ‖σ ζ‖ = 1 := Complex.norm_eq_one_of_pow_eq_one
    (by rw [← map_pow, hz.pow_eq_one, map_one]) hp.out.ne_zero
  have bound (j : Fin n) : |v (θ j)| ≤ ((A j).card : ℝ) := by
    have ev : σ (θ j : K) = (v (θ j) : ℂ) := σ.commutes (θ j)
    calc
      |v (θ j)| = ‖σ (θ j : K)‖ := by simp [ev]
      _ = ‖∑ a ∈ A j, (σ ζ) ^ a.val‖ := by rw [pres.2.2.2 j]; simp [period]
      _ ≤ ∑ a ∈ A j, ‖(σ ζ) ^ a.val‖ := norm_sum_le ..
      _ = _ := by simp [norm_pow, unit]
  have dis : (↑(univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint A := by
    intro i _ j _ ij
    apply Finset.disjoint_left.mpr
    intro a hi hj
    obtain ⟨⟨H, cosets⟩, part, _⟩ := pres
    obtain ⟨r, hr⟩ := cosets i
    obtain ⟨u, hu⟩ := (hr a).mp hi
    have nz : a ≠ 0 := hu ▸ mul_ne_zero r.ne_zero (u : (ZMod p)ˣ).ne_zero
    exact ij ((part a nz).unique hi hj)
  have card : ∑ j, (A j).card ≤ p := by
    rw [← card_biUnion dis]
    simpa using (univ.biUnion A).card_le_univ
  exact (sum_le_sum fun j _ => bound j).trans (by exact_mod_cast card)

/-- Written dyadic mesh rounding; the code uses integer numerators. -/
def roundedEntry {n : ℕ} (Q : ℕ) (c : Fin n → ℚ) : Fin n → ℚ :=
  fun j => (gridNumerator Q (c j) : ℚ) / Q

theorem entryMeshError (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ F θ A)
    (v : Place F) (Q : ℕ) (hQ : 0 < Q) (c : Fin n → ℚ) :
    |v (θ.equivFun.symm (roundedEntry Q c)) - v (θ.equivFun.symm c)| ≤ (p : ℝ)/(2*Q) := by
  have qp : (0 : ℝ) < Q := by exact_mod_cast hQ
  have eval (d : Fin n → ℚ) : v (θ.equivFun.symm d) = ∑ j, (d j : ℝ) * v (θ j) := by
    simp [Basis.equivFun_symm_apply, Algebra.smul_def]
  rw [eval, eval, ← sum_sub_distrib]
  calc
    _ ≤ ∑ j, |(roundedEntry Q c j : ℝ) * v (θ j) - (c j : ℝ) * v (θ j)| := abs_sum_le_sum_abs ..
    _ ≤ ∑ j, (1/(2*(Q : ℝ))) * |v (θ j)| := by
      apply sum_le_sum
      intro j _
      rw [← sub_mul, abs_mul]
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      have err := (show (|(gridNumerator Q (c j) : ℚ) - Q*c j| : ℝ) ≤ ((1/2 : ℚ) : ℝ) by
        exact_mod_cast gridNumerator_error Q (c j))
      push_cast at err
      simp only [roundedEntry, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]
      have id : (gridNumerator Q (c j) : ℝ)/Q - c j = (gridNumerator Q (c j)-Q*c j)/Q := by
        field_simp
      rw [id, abs_div, abs_of_pos qp, div_le_iff₀ qp]
      convert err using 1
      field_simp
    _ ≤ (1/(2*(Q : ℝ))) * p := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (periodRowBound hz pres v) (by positivity)
    _ = _ := by ring

/-- The squared norm of a real coordinate vector before applying its metric. -/
def energy {r : ℕ} (z : Fin r → ℝ) : ℝ := ∑ i, z i ^ 2

private theorem errorOnVector {r : ℕ} (D : Matrix (Fin r) (Fin r) ℝ) (z : Fin r → ℝ)
    (e : ℝ) (he : 0 ≤ e) (bound : ∀ i j, |D i j| ≤ e) :
    |z ⬝ᵥ D *ᵥ z| ≤ (r : ℝ)*e*energy z := by
  simp only [dotProduct, mulVec, Finset.mul_sum]
  calc
    _ ≤ ∑ i, |∑ j, z i * (D i j * z j)| := abs_sum_le_sum_abs ..
    _ ≤ ∑ i, ∑ j, |z i| * (e * |z j|) := by
      apply sum_le_sum
      intro i _
      refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun j _ => ?_)
      simp only [abs_mul]
      gcongr
      exact bound i j
    _ = e * (∑ i, |z i|)^2 := by
      simp_rw [← Finset.mul_sum]
      rw [← Finset.sum_mul]
      ring
    _ ≤ _ := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin r)) (fun _ => (1:ℝ)) (fun i => |z i|)
      simp only [one_mul, one_pow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, sq_abs] at h
      rw [mul_right_comm (r : ℝ) e, mul_comm _ e]
      exact mul_le_mul_of_nonneg_left h he

/-- Computable representative of the reset metric, 4/3 times the rounded
matrix. The input to rounding is G+sT in period coordinates. -/
def resetMetric {r n : ℕ} (Q : ℕ) (s : ℚ) (G T : Matrix (Fin r) (Fin r) (Fin n → ℚ)) :
    Matrix (Fin r) (Fin r) (Fin n → ℚ) :=
  fun i j k => 4/3 * roundedEntry Q (fun t => G i j t + s*T i j t) k

noncomputable def evaluate {n r : ℕ} {F : Type} [Field F] [NumberField F] (θ : Basis (Fin n) ℚ F)
    (v : Place F) (M : Matrix (Fin r) (Fin r) (Fin n → ℚ)) : Matrix (Fin r) (Fin r) ℝ :=
  (M.map θ.equivFun.symm).map v

/-- Loewner bounds of Lemma 17.4 on every real vector. The hypotheses on
G and T are precisely positivity and the supplied lower eigenvalue bound. -/
theorem resetMetricQuality_withError {r n : ℕ} {F : Type} [Field F] [NumberField F]
    {θ : Basis (Fin n) ℚ F} (m : ℕ) (v : Place F) (Q : ℕ)
    (entryError : ∀ c : Fin n → ℚ, |v (θ.equivFun.symm (roundedEntry Q c)) - v (θ.equivFun.symm c)|
      ≤ (m : ℝ)/(2*Q))
    (s : ℚ) (hs : 0 ≤ s) (G T : Matrix (Fin r) (Fin r) (Fin n → ℚ)) (τ : ℝ)
    (mesh : (r : ℝ) * (m/(2*(Q : ℝ))) ≤ s*τ/4) (z : Fin r → ℝ)
    (pos : 0 ≤ z ⬝ᵥ evaluate θ v G *ᵥ z) (lower : τ * energy z ≤ z ⬝ᵥ evaluate θ v T *ᵥ z) :
    let target := z ⬝ᵥ evaluate θ v G *ᵥ z + s * (z ⬝ᵥ evaluate θ v T *ᵥ z)
    let out := z ⬝ᵥ evaluate θ v (resetMetric Q s G T) *ᵥ z
    target ≤ out ∧ out ≤ (5/3)*target := by
  let c (i j : Fin r) : Fin n → ℚ := fun k => G i j k + s*T i j k
  let R : Matrix (Fin r) (Fin r) ℝ := fun i j => v (θ.equivFun.symm (roundedEntry Q (c i j)))
  let B := evaluate θ v G + (s : ℝ) • evaluate θ v T
  have evalLin (q : ℚ) (d : Fin n → ℚ) : v (θ.equivFun.symm (q • d)) = (q : ℝ)*v (θ.equivFun.symm d) := by
    rw [map_smul, Algebra.smul_def, map_mul]; simp
  have bs (i j : Fin r) : B i j = v (θ.equivFun.symm (c i j)) := by
    change _ = v (θ.equivFun.symm (G i j + s • T i j))
    rw [map_add, map_add, evalLin]
    rfl
  have outEq : evaluate θ v (resetMetric Q s G T) = (4/3 : ℝ) • R := by
    ext i j
    change v (θ.equivFun.symm ((4/3 : ℚ) • roundedEntry Q (c i j))) = _
    change _ = (4/3 : ℝ) * v (θ.equivFun.symm (roundedEntry Q (c i j)))
    rw [evalLin]; norm_num
  have err := errorOnVector (R-B) z (m/(2*(Q : ℝ))) (by positivity) (fun i j => by
    change |R i j - B i j| ≤ _
    rw [bs]; exact entryError _)
  have en : 0 ≤ energy z := sum_nonneg fun i _ => sq_nonneg _
  have hs' : (0 : ℝ) ≤ s := by exact_mod_cast hs
  have e := (mul_le_mul_of_nonneg_right mesh en).trans_eq (by ring :
    ((s : ℝ)*τ/4)*energy z = s*(τ*energy z)/4)
  have low := mul_le_mul_of_nonneg_left lower hs'
  dsimp only
  rw [outEq, smul_mulVec, dotProduct_smul]
  simp only [B, sub_mulVec, add_mulVec, smul_mulVec, dotProduct_sub, dotProduct_add, dotProduct_smul,
    smul_eq_mul] at err
  obtain ⟨lo, hi⟩ := abs_le.mp err
  change _ ≤ 4 / 3 * _ ∧ 4 / 3 * _ ≤ _
  constructor <;> linarith

/-- Loewner bounds of Lemma 17.4 on every real vector. The hypotheses on
G and T are precisely positivity and the supplied lower eigenvalue bound. -/
theorem resetMetricQuality {r : ℕ} (hz : IsPrimitiveRoot ζ p)
    (pres : IsPeriodPresentation ζ F θ A) (v : Place F) (Q : ℕ) (hQ : 0 < Q)
    (s : ℚ) (hs : 0 ≤ s) (G T : Matrix (Fin r) (Fin r) (Fin n → ℚ)) (τ : ℝ)
    (mesh : (r : ℝ) * (p/(2*(Q : ℝ))) ≤ s*τ/4) (z : Fin r → ℝ)
    (pos : 0 ≤ z ⬝ᵥ evaluate θ v G *ᵥ z) (lower : τ * energy z ≤ z ⬝ᵥ evaluate θ v T *ᵥ z) :
    let target := z ⬝ᵥ evaluate θ v G *ᵥ z + s * (z ⬝ᵥ evaluate θ v T *ᵥ z)
    let out := z ⬝ᵥ evaluate θ v (resetMetric Q s G T) *ᵥ z
    target ≤ out ∧ out ≤ (5/3)*target := by
  exact resetMetricQuality_withError p v Q (entryMeshError hz pres v Q hQ) s hs G T τ mesh z pos lower

end PrimeFiltration.OneField
