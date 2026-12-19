import PrimeFiltration.PeriodRankOneRoot
import PrimeFiltration.PeriodGaussianTail
import QL.Text.Alg.Semantics.Prob

namespace PrimeFiltration.RankOne
open QL Module NumberField Matrix

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K} [IsTotallyReal F]

omit [IsTotallyReal F] in
private theorem scalar_place_error (v : Place F) (u c : Fin 1 → F) :
    ‖complexValue (atPlace v (u-c)) (fun _ => 1)‖ = |v (u 0)-v (c 0)| := by
  simp [complexValue_apply, atPlace, dotProduct, Pi.sub_apply, map_sub,
    ← Complex.ofReal_sub]

omit [IsTotallyReal F] in
private theorem scalar_hermitian (x : F) (v : Place F) :
    hermitianProduct ((formMatrix x).map v) (fun _ => 1) = v x := by
  simp [hermitianProduct_apply, sesq_apply, dotProduct, mulVec, formMatrix]

private theorem degree_log_le {m : ℕ} (hm : 0 < m) :
    1 ≤ Real.log (20 * (m : ℝ)) := by
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  calc
    1 ≤ Real.log 20 := by interval
    _ ≤ Real.log (20 * (m : ℝ)) := Real.log_le_log (by norm_num) (by linarith)

omit [Fact p.Prime] [IsCyclotomicExtension {p} ℚ K] [IsTotallyReal F] in
private theorem scalar_width (n : ℕ) (s : ℚ) (H : F) (k : ℕ) :
    let a : ℚ := 64 * (p : ℚ)^2 * n * s
    ∀ v : Place F, v ((a : F) * H^(2*k)) =
      64 * (p : ℝ)^2 * (n : ℝ) * (s : ℝ) * ((v H)^k)^2 := by
  intro a v
  simp only [map_mul, map_ratCast, map_pow, a, Rat.cast_mul, Rat.cast_pow,
    Rat.cast_ofNat, Rat.cast_natCast, map_natCast, map_ofNat, two_mul, pow_add]
  ring

set_option maxHeartbeats 800000 in
/-- One scalar sample passes the all-place error bound with probability
at least three quarters. The variance cap is expressed in the unpowered
line metric at each real place. -/
theorem periodScalarGaussian_reject_quarter (hz : IsPrimitiveRoot ζ p) {D : ℕ}
    {M : HermitianLattice F (Fin 1)} [M.Full] {φ : Matrix (Fin 1) (Fin 1) F}
    {S : F} (integral : M.HasIntegralValues φ) (pos : TotPos φ)
    (width : TotPos (formMatrix S))
    (trace : ∑ v : Place F, (((formMatrix S).map v)⁻¹ * φ.map v).trace ≤ 1/(2^6*(p : ℝ)^2))
    {e : Fin D → Fin 1 → F} (he : IsZBasis (sharpMod M.carrierModule) e)
    (c : Fin 1 → F) (eighth : Bool) (H : F) (k : ℕ) (ρ : ℚ) (hρ : 0 ≤ ρ)
    (hH : ∀ v : Place F, 0 < v H)
    (cap : ∀ v : Place F, Real.log (20 * (finrank ℚ F : ℝ)) * finrank ℚ F * v S ≤
      ((ρ : ℝ) * (v H)^k)^2) :
    (periodInstOn p e φ (formMatrix S) c eighth).law.prob
      {y | ¬ ∀ v : Place F, |v (ofCoordsOn e y 0) - v (c 0)| ≤ (ρ : ℝ) * (v H)^k} ≤ 1/4 := by
  let x := Real.log (20 * (finrank ℚ F : ℝ))
  have x1 : 1 ≤ x := degree_log_le finrank_pos
  let μ := (periodInstOn p e φ (formMatrix S) c eighth).law
  let event (v : Place F) : Set (Fin D → ℤ) :=
    {y | ¬ ‖complexValue (atPlace v (ofCoordsOn e y - c)) (fun _ => 1)‖^2 ≤
      x * finrank ℚ F * hermitianProduct ((formMatrix S).map v) (fun _ => 1)}
  have tail (v : Place F) : μ.prob (event v) ≤ 5 * Real.exp (-x) :=
    periodInstOn_tail hz integral pos width trace he c eighth v (fun _ => 1) x1
  refine (PMF.pr_le_sum_of_subset μ ?_).trans
    ((Finset.sum_le_sum fun v _ => tail v).trans ?_)
  · intro y hy
    by_contra! all
    apply hy
    intro v
    have inequality : ‖complexValue (atPlace v (ofCoordsOn e y - c)) (fun _ => 1)‖^2 ≤
        x * finrank ℚ F * hermitianProduct ((formMatrix S).map v) (fun _ => 1) :=
      not_not.mp (all v)
    rw [scalar_place_error, scalar_hermitian] at inequality
    exact le_of_sq_le_sq (inequality.trans (cap v)) (by positivity [hH v])
  · have npos : (0 : ℝ) < finrank ℚ F := by exact_mod_cast (finrank_pos (R := ℚ) (M := F))
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_place]
    dsimp only [x]
    rw [Real.exp_neg,
      Real.exp_log (by positivity)]
    field_simp
    norm_num

/-- The width for the rank-one Gaussian sampler. -/
def periodScalarWidth (p n : ℕ) (s : ℚ) := 64 * (p : ℚ)^2 * n * s

omit [IsTotallyReal F] in
private theorem scalar_posDef (S : F) (h : ∀ v : Place F, 0 < v S) :
    TotPos (formMatrix S) :=
  fun v => posDef_unique.2 (h v)

omit [IsCyclotomicExtension {p} ℚ K] in
/-- The explicit width has the conductor-scaled relative trace required
by the Gaussian oracle. -/
theorem periodScalarWidth_spec (H Y : F) (k : ℕ) (s : ℚ) (hs : 0 < s)
    (hH : ∀ v : Place F, 0 < v H)
    (major : ∀ v : Place F, v Y ≤ (s : ℝ) * (v H)^(2*k)) :
    let n := finrank ℚ F
    let S := ((periodScalarWidth p n s : ℚ) : F) * H^(2*k)
    TotPos (formMatrix S) ∧
      (∑ v : Place F, (((formMatrix S).map v)⁻¹ * (formMatrix Y).map v).trace) ≤ 1/(2^6*(p : ℝ)^2) := by
  let n := finrank ℚ F
  let S := ((periodScalarWidth p n s : ℚ) : F) * H^(2*k)
  have npos : (0 : ℝ) < n := by exact_mod_cast (finrank_pos (R := ℚ) (M := F))
  have ppos : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have spos : 0 < (s : ℝ) := Rat.cast_pos.2 hs
  have width (v : Place F) : v S = 64 * (p : ℝ)^2 * (n : ℝ) * (s : ℝ) * ((v H)^k)^2 :=
    scalar_width (p := p) n s H k v
  have vp (v : Place F) : 0 < v S := by rw [width]; positivity [hH v]
  have trace (v : Place F) :
      (((formMatrix S).map v)⁻¹ * (formMatrix Y).map v).trace = v Y / v S := by
    have inv : ((formMatrix S).map v)⁻¹ = formMatrix ((v S)⁻¹) := by
      apply Matrix.inv_eq_left_inv
      ext i j
      have h : i = j := Subsingleton.elim _ _
      subst j
      simp [Matrix.mul_apply, formMatrix, (vp v).ne']
    rw [inv]
    simp [Matrix.trace, Matrix.mul_apply, formMatrix, div_eq_mul_inv, mul_comm]
  refine ⟨scalar_posDef S vp, ?_⟩
  have localBound (v : Place F) :
      (((formMatrix S).map v)⁻¹ * (formMatrix Y).map v).trace ≤ 1/(64*(p : ℝ)^2*n) := by
    rw [trace, div_le_div_iff₀ (vp v) (by positivity), one_mul, width]
    have eq : v H ^ (2*k) = (v H ^ k)^2 := by rw [mul_comm 2 k, pow_mul]
    have majorV := major v
    rw [eq] at majorV
    calc
      _ ≤ (s : ℝ) * (v H ^ k)^2 * (64*(p : ℝ)^2*n) :=
        mul_le_mul_of_nonneg_right majorV (by positivity)
      _ = _ := by ring
  calc
    _ ≤ ∑ _ : Place F, 1/(64*(p : ℝ)^2*n) := Finset.sum_le_sum fun v _ => localBound v
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_place]
      change (n : ℝ) * (1/(64*(p : ℝ)^2*n)) = 1/(2^6*(p : ℝ)^2)
      norm_num
      field_simp

end PrimeFiltration.RankOne
