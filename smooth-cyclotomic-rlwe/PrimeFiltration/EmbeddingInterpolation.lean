import PrimeFiltration.BlockLift
import PrimeFiltration.PeriodReset
import QL.Data.Matrix.Basic

namespace PrimeFiltration.OneField
open QL NumberField Matrix Module Finset
open scoped Classical

/-- The trace-dual selector, viewed through real embeddings. -/
theorem realEmbeddingSelector {E : Type} [Field E] [NumberField E]
    {n : ℕ} (b : Basis (Fin n) ℚ E) (v w : Place E) :
    ∑ j, v (b j) * w (b.traceDual j) = if v = w then 1 else 0 := by
  classical
  let lift (u : Place E) := (Complex.ofRealHom.comp u).toRatAlgHom
  have injective : Function.Injective lift := fun u u' eq =>
    RingHom.ext fun x => Complex.ofReal_injective (congrFun (congrArg DFunLike.coe eq) x)
  have sel := congrArg Complex.re (embeddingSelector b (lift v) (lift w))
  by_cases eq : v = w
  · subst w
    simpa [lift, Complex.re_sum] using sel
  · have ne := fun h => eq (injective h)
    rw [ite_eq_right ne] at sel
    simpa [lift, Complex.re_sum, eq] using sel

/-- An exact real place tuple has these real period coordinates. -/
theorem interpolateReal {E : Type} [Field E] [NumberField E]
    {n m : ℕ} (b : Basis (Fin n) ℚ E) (places : Fin m ↪ Place E) (y : Fin m → ℝ) (v : Fin m) :
    (∑ j, (∑ w, places w (b.traceDual j) * y w) * places v (b j)) = y v := by
  calc
    _ = ∑ w, (∑ j, places v (b j) * places w (b.traceDual j)) * y w := by
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro w _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = y v := by
      simp [realEmbeddingSelector, places.injective.eq_iff, ite_mul]

/-- Interpolate a rational approximation to a place tuple with a rational
approximation to the trace-dual table, then round on the requested mesh. -/
def writeInterpolant {n m : ℕ} (Q : ℕ) (dual : Matrix (Fin n) (Fin m) ℚ) (y : Fin m → ℚ) :
    Fin n → ℚ := roundedEntry Q (dual *ᵥ y)

/-- The rational interpolation and mesh step has polynomial bit cost,
uniformly in the matrix dimensions. -/
theorem writeInterpolant_poly {Γ : Ctx} {n m Q : Γ.ι → ℕ}
    {dual : ∀ i, Matrix (Fin (n i)) (Fin (m i)) ℚ} {y : ∀ i, Fin (m i) → ℚ}
    (hQ : Poly Γ Q) (hdual : Poly Γ dual) (hy : Poly Γ y) :
    Poly Γ fun i => writeInterpolant (Q i) (dual i) (y i) := by
  have product := Poly.mulVec (Poly.const (1 : ℚ)) hdual hy
  apply Poly.lam product.enum_of_fun
  simp only [writeInterpolant, roundedEntry, gridNumerator]
  poly

/-- An explicit bound on written grid numerators. When the dual and signed
values are bounded independently of the source expression, so is this bound. -/
theorem interpolant_numerator_bound {n m : ℕ} (Q : ℕ) (dual : Matrix (Fin n) (Fin m) ℚ)
    (y : Fin m → ℚ) {U V : ℝ} (hV : 0 ≤ V)
    (dualBound : ∀ j w, |(dual j w : ℝ)| ≤ V) (valueBound : ∀ w, |(y w : ℝ)| ≤ U)
    (j : Fin n) :
    |(gridNumerator Q ((dual *ᵥ y) j) : ℝ)| ≤ Q * ((m : ℝ) * (V * U)) + 1 / 2 := by
  have bound : |((dual *ᵥ y) j : ℝ)| ≤ (m : ℝ) * (V * U) := by
    simp only [mulVec, dotProduct, Rat.cast_sum, Rat.cast_mul]
    refine (abs_sum_le_sum_abs ..).trans ?_
    calc
      _ ≤ ∑ _ : Fin m, V * U := by
        apply Finset.sum_le_sum
        intro w _
        rw [abs_mul]
        exact mul_le_mul (dualBound j w) (valueBound w) (abs_nonneg _) hV
      _ = _ := by simp [nsmul_eq_mul]
  have err : |(gridNumerator Q ((dual *ᵥ y) j) : ℝ) - Q * ((dual *ᵥ y) j : ℝ)| ≤ 1 / 2 := by
    have h : (|(gridNumerator Q ((dual *ᵥ y) j) : ℚ) - Q * (dual *ᵥ y) j| : ℝ) ≤
        ((1 / 2 : ℚ) : ℝ) := by
      exact_mod_cast gridNumerator_error Q ((dual *ᵥ y) j)
    push_cast at h
    exact h
  calc
    _ ≤ |(gridNumerator Q ((dual *ᵥ y) j) : ℝ) - Q * ((dual *ᵥ y) j : ℝ)| +
        |(Q : ℝ) * ((dual *ᵥ y) j : ℝ)| := by
      simpa only [sub_add_cancel] using
        abs_add_le ((gridNumerator Q ((dual *ᵥ y) j) : ℝ) - Q * ((dual *ᵥ y) j : ℝ))
          ((Q : ℝ) * ((dual *ᵥ y) j : ℝ))
    _ ≤ _ := by
      have absMul : |(Q : ℝ) * ((dual *ᵥ y) j : ℝ)| =
          (Q : ℝ) * |((dual *ᵥ y) j : ℝ)| := by
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg Q : (0 : ℝ) ≤ Q)]
      rw [absMul, add_comm]
      exact add_le_add (mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg Q)) err

variable {p n m : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ F} {A : Fin n → Finset (ZMod p)}

private theorem periodEvaluation (v : Place F) (c : Fin n → ℚ) :
    v (θ.equivFun.symm c) = ∑ j, (c j : ℝ) * v (θ j) := by
  simp [Basis.equivFun_symm_apply, Algebra.smul_def]

/-- Each period coordinate has a certified error from the approximate dual
and place values. The place error is amplified by at most the conductor,
plus the final grid error. -/
theorem writeInterpolant_error (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ F θ A)
    (places : Fin m ↪ Place F) (Q : ℕ) (hQ : 0 < Q)
    (dual : Matrix (Fin n) (Fin m) ℚ) (y : Fin m → ℚ) (target : Fin m → ℝ)
    {d e U V : ℝ} (hd : 0 ≤ d) (he : 0 ≤ e) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (dualErr : ∀ j w, |(dual j w : ℝ) - places w (θ.traceDual j)| ≤ d)
    (valueErr : ∀ w, |(y w : ℝ) - target w| ≤ e)
    (valueBound : ∀ w, |(y w : ℝ)| ≤ U)
    (dualBound : ∀ j w, |places w (θ.traceDual j)| ≤ V)
    (v : Fin m) :
    |places v (θ.equivFun.symm (writeInterpolant Q dual y)) - target v| ≤
      (p : ℝ) * ((m : ℝ) * (d * U + V * e)) + (p : ℝ) / (2 * Q) := by
  let c := dual *ᵥ y
  let ideal (j : Fin n) := ∑ w, places w (θ.traceDual j) * target w
  let δ := (m : ℝ) * (d * U + V * e)
  have coeff (j : Fin n) : |(c j : ℝ) - ideal j| ≤ δ := by
    simp only [c, ideal, mulVec, dotProduct, Rat.cast_sum, Rat.cast_mul, ← Finset.sum_sub_distrib]
    apply (abs_sum_le_sum_abs ..).trans
    have err (w : Fin m) : |(dual j w : ℝ) * (y w : ℝ) -
        places w (θ.traceDual j) * target w| ≤ d * U + V * e := by
      rw [show (dual j w : ℝ) * (y w : ℝ) - places w (θ.traceDual j) * target w =
        ((dual j w : ℝ) - places w (θ.traceDual j)) * (y w : ℝ) +
          places w (θ.traceDual j) * ((y w : ℝ) - target w) by ring]
      refine (abs_add_le ..).trans (add_le_add ?_ ?_)
      · rw [abs_mul]
        exact mul_le_mul (dualErr j w) (valueBound w) (abs_nonneg _) hd
      · rw [abs_mul]
        exact mul_le_mul (dualBound j w) (valueErr w) (abs_nonneg _) hV
    simpa only [δ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
      (Finset.sum_le_sum fun w (_ : w ∈ (Finset.univ : Finset (Fin m))) => err w)
  have before : |places v (θ.equivFun.symm c) - target v| ≤ (p : ℝ) * δ := by
    rw [periodEvaluation, ← interpolateReal θ places target v, ← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ j, |(c j : ℝ) * places v (θ j) - ideal j * places v (θ j)| := abs_sum_le_sum_abs ..
      _ ≤ ∑ j, δ * |places v (θ j)| := by
        apply Finset.sum_le_sum
        intro j _
        rw [← sub_mul, abs_mul]
        exact mul_le_mul_of_nonneg_right (coeff j) (abs_nonneg _)
      _ ≤ (p : ℝ) * δ := by
        rw [← Finset.mul_sum, mul_comm (p : ℝ)]
        exact mul_le_mul_of_nonneg_left (periodRowBound hz pres (places v)) (by dsimp [δ]; positivity)
  have mesh := entryMeshError hz pres (places v) Q hQ c
  change |places v (θ.equivFun.symm (roundedEntry Q c)) - target v| ≤ _
  rw [show places v (θ.equivFun.symm (roundedEntry Q c)) - target v =
      (places v (θ.equivFun.symm (roundedEntry Q c)) - places v (θ.equivFun.symm c)) +
        (places v (θ.equivFun.symm c) - target v) by ring]
  exact (abs_add_le ..).trans ((add_le_add mesh before).trans_eq (add_comm ..))

end PrimeFiltration.OneField
