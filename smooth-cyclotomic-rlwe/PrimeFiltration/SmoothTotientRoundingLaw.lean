import PrimeFiltration.TableSamplerTail
import PrimeFiltration.SmoothTotientFirstMoment
import PrimeFiltration.PrimePowerLatticeRounding

namespace PrimeFiltration

open QL Matrix NumberField Module OneField
open scoped ENNReal MatrixOrder

variable {m : ℕ} [NeZero m] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {m} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    [IsTotallyReal F] {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]

omit [IsCyclotomicExtension {m} ℚ K] in
theorem smoothRoundingWidth_valid {S : NLat F ι} {a : MForm F ι}
    (ha : S.IsMajorized a) :
    let W := (latticeRoundingWidth (finrank ℚ F*m) (finrank ℚ F) : F) • a.G
    TotPos W ∧ ∑ v : Place F, ((W.map v)⁻¹ * a.φ.map v).trace ≤ 1/(2^6*((finrank ℚ F*m^2 : ℕ) : ℝ)) := by
  let N := finrank ℚ F
  let C := 64 * (finrank ℚ F*m)^2
  have ppos : 0 < finrank ℚ F*m := Nat.mul_pos finrank_pos (NeZero.pos m)
  have cpos : 0 < C := by dsimp [C]; positivity
  have Npos : 0 < N := finrank_pos
  constructor
  · intro v
    rw [Matrix.map_smul_ringHom, map_natCast]
    exact (ha.pos v).smul (by exact_mod_cast latticeRoundingWidth_pos (finrank ℚ F*m) N ppos Npos)
  · have h := ha.toTraceCond.sum_trace_le cpos
    norm_num only [latticeRoundingWidth, C, N, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h ⊢
    refine h.trans ?_
    have tp : (0 : ℝ) < ((finrank ℚ F*m^2 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.mul_pos finrank_pos (pow_pos (NeZero.pos m) _))
    have one : (1 : ℝ) ≤ N := by exact_mod_cast Npos
    apply div_le_div_of_nonneg_left (by norm_num)
      (mul_pos (by norm_num) (by simpa only [Nat.cast_mul, Nat.cast_pow] using tp))
    calc
      _ = (64 : ℝ) * (N : ℝ) * (m : ℝ)^2 := by norm_num [N, mul_assoc]
      _ ≤ 64 * ((N : ℝ)*(m : ℝ))^2 := by
        have tn : 0 ≤ (N : ℝ)*((N : ℝ)-1) := mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.2 one)
        nlinarith only [mul_nonneg (sq_nonneg (m : ℝ)) tn]

set_option maxHeartbeats 600000 in
/-- One oracle draw passes the norm test with probability at least 3/4
under the conductor-scaled tolerance. The center can be arbitrary. -/
theorem smoothLatticeRounding_reject (root : IsPrimitiveRoot ζ m)
    {D : ℕ} {S : NLat F ι} [S.toHermitianLattice.Full] {a : MForm F ι}
    (ha : S.IsMajorized a) {e : Fin D → ι → F}
    (he : IsZBasis (sharpMod S.carrierModule) e) {lift : (ι → F) →ₗ[F] Matrix κ κ F}
    {A : Matrix κ κ F} {ε cardBound : ℝ} (hd : S.RoundingData lift A ε cardBound)
    {ρ : ℚ} (hρ : latticeRoundingTheta (finrank ℚ F*m) (finrank ℚ F) cardBound * Real.sqrt a.s * ε ≤ ρ)
    (c : ι → F) :
    let W := (latticeRoundingWidth (finrank ℚ F*m) (finrank ℚ F) : F) • a.G
    (primePowerInstOn (finrank ℚ F*m^2) e a.φ W c false).law.prob {y |
      ¬ AbsLe (lift (ofCoordsOn e y - c)) ((ρ : F) • A)} ≤ 1/4 := by
  classical
  let N := finrank ℚ F
  let W := (latticeRoundingWidth (finrank ℚ F*m) N : F) • a.G
  let J := primePowerInstOn (finrank ℚ F*m^2) e a.φ W c false
  let x := Real.log (20 * N * cardBound)
  let b := latticeRoundingTheta (finrank ℚ F*m) N cardBound * Real.sqrt a.s
  have Npos : 0 < N := finrank_pos
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast Npos
  have hm : 1 ≤ cardBound := hd.one_le
  have hx : 1 ≤ x := by
    dsimp only [x]
    have bound : (20 : ℝ) ≤ 20 * N * cardBound := by nlinarith [mul_nonneg (sub_nonneg.2 hN) (sub_nonneg.2 hm)]
    have hlog : (1 : ℝ) ≤ Real.log 20 := by interval
    exact hlog.trans (Real.log_le_log (by norm_num) bound)
  have hb : 0 ≤ b := by dsimp [b, latticeRoundingTheta]; positivity
  have hbd : b * ε ≤ (ρ : ℝ) := hρ
  obtain ⟨Z,hZ,hpass⟩ := hd.exists_points
  obtain ⟨hW,htrace⟩ := smoothRoundingWidth_valid (m := m) ha
  have card : (Fintype.card ((v : Place F) × Z v) : ℝ) ≤ (N : ℝ) * cardBound := by
    simp only [Fintype.card_sigma, Fintype.card_coe, Nat.cast_sum]
    refine (Finset.sum_le_sum fun v _ => (hZ v).2).trans_eq ?_
    simp [card_place, N]
  have tail (q : (v : Place F) × Z v) :=
    tableInstOn_tail (NeZero.pos m) (fun _ h => cyclotomic_smul_mem_of_mem_sharpMod root F h) Npos
      (degree_mul_normalizedTrace_integral F) ha.integral.val ha.integral.totPos hW htrace he c false q.1 q.2.1 hx
  have pointwise (y : Fin D → ℤ) (v : Place F) (z : ι → ℂ) (hz' : z ∈ Z v)
      (hy : ‖complexValue (atPlace v (ofCoordsOn e y - c)) z‖ ^ 2 ≤
        x * N * hermitianProduct (W.map v) z) :
      ‖complexValue (atPlace v (ofCoordsOn e y - c)) z‖ ≤ b := by
    apply le_of_sq_le_sq _ hb
    have hg := ha.herm_le ((hZ v).1 hz')
    have hs : (0 : ℝ) < a.s := by exact_mod_cast ha.s_pos
    have hwidth : hermitianProduct (W.map v) z =
        (64 * ((finrank ℚ F*m : ℕ) : ℝ)^2 * N) * hermitianProduct (a.G.map v) z := by
      rw [Matrix.map_smul_ringHom, hermitianProduct_smul, map_natCast]
      simp only [latticeRoundingWidth, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [hwidth] at hy
    calc _ ≤ x * N * ((64 * ((finrank ℚ F*m : ℕ) : ℝ)^2 * N) * a.s) :=
          hy.trans (by gcongr)
      _ = b^2 := by
          dsimp only [b, latticeRoundingTheta]
          rw [mul_pow, mul_pow, Real.sq_sqrt hs.le, Real.sq_sqrt (zero_le_one.trans hx)]
          push_cast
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
    calc _ ≤ (N : ℝ) * cardBound * (5 * Real.exp (-x)) := by gcongr
      _ = 1/4 := by
        rw [show x = Real.log (20 * N * cardBound) from rfl, Real.exp_neg, Real.exp_log (by positivity)]
        field_simp; norm_num


end PrimeFiltration
