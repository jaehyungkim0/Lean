import PrimeFiltration.PeriodGaussianTail
import QL.P01.Round.Rounding

namespace PrimeFiltration.OneField
open QL NumberField Module Matrix
open scoped MatrixOrder

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    [IsTotallyReal F] {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- The width justified by normalized trace integrality at conductor p. -/
def latticeRoundingWidth (p n : ℕ) : ℕ := 64 * p^2 * n

/-- The tail multiplier for the finite norming sets of a rounding test. -/
noncomputable def latticeRoundingTheta (p n : ℕ) (m : ℝ) : ℝ :=
  8 * p * n * Real.sqrt (Real.log (20 * n * m))

theorem latticeRoundingWidth_pos (p n : ℕ) (hp : 0 < p) (hn : 0 < n) :
    0 < latticeRoundingWidth p n := by
  unfold latticeRoundingWidth
  positivity

omit [IsCyclotomicExtension {p} ℚ K] in
theorem latticeRoundingWidth_valid {S : NLat F ι} {a : MForm F ι}
    (ha : S.IsMajorized a) :
    let W := (latticeRoundingWidth p (finrank ℚ F) : F) • a.G
    TotPos W ∧ ∑ v : Place F, ((W.map v)⁻¹ * a.φ.map v).trace ≤ 1/(2^6*(p : ℝ)^2) := by
  let N := finrank ℚ F
  let C := 64 * p^2
  have ppos := (Fact.out : p.Prime).pos
  have cpos : 0 < C := by dsimp [C]; positivity
  have Npos : 0 < N := finrank_pos
  constructor
  · intro v
    rw [Matrix.map_smul_ringHom, map_natCast]
    exact (ha.pos v).smul (by exact_mod_cast latticeRoundingWidth_pos p N ppos Npos)
  · have h := ha.toTraceCond.sum_trace_le cpos
    norm_num only [latticeRoundingWidth, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, C, N, Nat.reducePow] at h ⊢
    exact h

set_option maxHeartbeats 600000 in
/-- One oracle draw passes the norm test with probability at least 3/4
under the conductor-scaled tolerance. The center can be arbitrary. -/
theorem periodLatticeRounding_reject (hz : IsPrimitiveRoot ζ p)
    {D : ℕ} {S : NLat F ι} [S.toHermitianLattice.Full] {a : MForm F ι}
    (ha : S.IsMajorized a) {e : Fin D → ι → F}
    (he : IsZBasis (sharpMod S.carrierModule) e) {lift : (ι → F) →ₗ[F] Matrix κ κ F}
    {A : Matrix κ κ F} {ε m : ℝ} (hd : S.RoundingData lift A ε m)
    {ρ : ℚ} (hρ : latticeRoundingTheta p (finrank ℚ F) m * Real.sqrt a.s * ε ≤ ρ)
    (c : ι → F) :
    let W := (latticeRoundingWidth p (finrank ℚ F) : F) • a.G
    (periodInstOn p e a.φ W c false).law.prob {y |
      ¬ AbsLe (lift (ofCoordsOn e y - c)) ((ρ : F) • A)} ≤ 1/4 := by
  classical
  let N := finrank ℚ F
  let W := (latticeRoundingWidth p N : F) • a.G
  let J := periodInstOn p e a.φ W c false
  let x := Real.log (20 * N * m)
  let b := latticeRoundingTheta p N m * Real.sqrt a.s
  have Npos : 0 < N := finrank_pos
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast Npos
  have hm : 1 ≤ m := hd.one_le
  have hx : 1 ≤ x := by
    dsimp only [x]
    have bound : (20 : ℝ) ≤ 20 * N * m := by nlinarith [mul_nonneg (sub_nonneg.2 hN) (sub_nonneg.2 hm)]
    have hlog : (1 : ℝ) ≤ Real.log 20 := by interval
    exact hlog.trans (Real.log_le_log (by norm_num) bound)
  have hb : 0 ≤ b := by dsimp [b, latticeRoundingTheta]; positivity
  have hbd : b * ε ≤ (ρ : ℝ) := hρ
  obtain ⟨Z,hZ,hpass⟩ := hd.exists_points
  obtain ⟨hW,htrace⟩ := latticeRoundingWidth_valid (p := p) ha
  have card : (Fintype.card ((v : Place F) × Z v) : ℝ) ≤ (N : ℝ) * m := by
    simp only [Fintype.card_sigma, Fintype.card_coe, Nat.cast_sum]
    refine (Finset.sum_le_sum fun v _ => (hZ v).2).trans_eq ?_
    simp [card_place, N]
  have tail (q : (v : Place F) × Z v) :=
    periodInstOn_tail hz ha.integral.val ha.integral.totPos hW htrace he c false q.1 q.2.1 hx
  have pointwise (y : Fin D → ℤ) (v : Place F) (z : ι → ℂ) (hz' : z ∈ Z v)
      (hy : ‖complexValue (atPlace v (ofCoordsOn e y - c)) z‖ ^ 2 ≤
        x * N * hermitianProduct (W.map v) z) :
      ‖complexValue (atPlace v (ofCoordsOn e y - c)) z‖ ≤ b := by
    apply le_of_sq_le_sq _ hb
    have hp := ha.herm_le ((hZ v).1 hz')
    have hs : (0 : ℝ) < a.s := by exact_mod_cast ha.s_pos
    have hwidth : hermitianProduct (W.map v) z =
        (64 * (p : ℝ)^2 * N) * hermitianProduct (a.G.map v) z := by
      rw [Matrix.map_smul_ringHom, hermitianProduct_smul, map_natCast]
      simp only [latticeRoundingWidth, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [hwidth] at hy
    calc _ ≤ x * N * ((64 * (p : ℝ)^2 * N) * a.s) :=
          hy.trans (by gcongr)
      _ = b^2 := by
          dsimp only [b, latticeRoundingTheta]
          rw [mul_pow, mul_pow, Real.sq_sqrt hs.le, Real.sq_sqrt (zero_le_one.trans hx)]
          ring
  change J.law.prob _ ≤ _
  refine (PMF.pr_le_sum_of_subset (E := fun q : (v : Place F) × Z v => {y |
    ¬ ‖complexValue (atPlace q.1 (ofCoordsOn e y - c)) q.2.1‖ ^ 2 ≤
      x * N * hermitianProduct (W.map q.1) q.2.1}) _ ?_).trans
    ((Finset.sum_le_sum fun q _ => tail q).trans ?_)
  · intro y hy
    by_contra! good
    exact hy (hpass b ρ _ hb hbd fun v z hz' => pointwise y v z hz' (le_of_not_gt (good ⟨v,z,hz'⟩)))
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    calc _ ≤ (N : ℝ) * m * (5 * Real.exp (-x)) := by gcongr
      _ = 1/4 := by
        rw [show x = Real.log (20 * N * m) from rfl, Real.exp_neg, Real.exp_log (by positivity)]
        field_simp; norm_num

end PrimeFiltration.OneField
