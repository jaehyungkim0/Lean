import PrimeFiltration.PrimePowerQuadricShear
import PrimeFiltration.PeriodImprovementTail
import PrimeFiltration.PrimePowerSampler

namespace PrimeFiltration

open QL QL.Descent Matrix Module NumberField OneField ProbabilityTheory Finset
open scoped MatrixOrder

variable {p a t : ℕ} [hp : Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p ^ (a+1)} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {ι : Type} [Fintype ι] [DecidableEq ι] [IsTotallyReal F]

/-- Conductor-scaled integrality and the relative trace bound give the
mass hypothesis needed for the generic Gaussian tail lemma. -/
theorem primePowerSharpMass_le (root : IsPrimitiveRoot ζ (p ^ (a+1))) (odd : p ≠ 2)
    (ht : 0 < t) (clears : ∀ x : 𝓞 F, IsIntegral ℤ ((t : ℚ) * tr (x : F)))
    {M : HermitianLattice F ι} [M.Full] {φ S : Matrix ι ι F}
    (integral : M.HasIntegralValues φ) (pos : TotPos φ) (width : TotPos S)
    (trace : ∑ v : Place F, ((S.map v)⁻¹ * φ.map v).trace ≤ 1/(2^6*((t*p^2 : ℕ) : ℝ))) :
    (Metric.ofE S width).mass (sharpMod M.carrierModule) - 1 ≤ 1/100 := by
  let scale : ℚ := (t*p^2 : ℕ)
  let ψ : Matrix ι ι F := (scale : F) • φ
  have ap : (0 : ℝ) < ((t*p^2 : ℕ) : ℝ) := by exact_mod_cast (Nat.mul_pos ht (pow_pos hp.out.pos _))
  have ψPos : TotPos ψ := by
    intro v
    change (((scale : F) • φ).map v).PosDef
    rw [Matrix.map_smul_ringHom, map_ratCast]
    exact (pos v).smul (by dsimp [scale]; exact_mod_cast ap)
  let H := Metric.ofE ψ ψPos
  apply mass_sharpMod_sub_one_le (H := H) ?_ ?_
  · intro y hy ne
    obtain ⟨z, zEq⟩ := IsIntegrallyClosed.isIntegral_iff.1 (primePowerSharpGramIntegral odd root clears integral hy hy)
    have eval : H.inner y y = (z : ℝ) := by
      rw [show H = Metric.ofE ψ ψPos from rfl, (Metric.over_ofE ψ ψPos).inner_eq]
      change (tr (y ⬝ᵥ ((scale : F) • φ) *ᵥ y) : ℝ) = z
      rw [smul_mulVec, dotProduct_smul, Rat.cast_smul_eq_qsmul, map_smul, smul_eq_mul]
      exact_mod_cast zEq.symm
    have positive : (0 : ℝ) < (z : ℝ) := eval ▸ mean_pos fun v => Metric.squaredNormAt_pos _ v ne
    have low : (1 : ℤ) ≤ z := by
      have posz : (0 : ℤ) < z := by exact_mod_cast positive
      omega
    rw [eval]
    exact (by exact_mod_cast low : (1 : ℝ) ≤ z).trans (le_mul_of_one_le_left positive.le (by norm_num))
  · have entries (v : Place F) : ((S.map v)⁻¹ * H.gram v).trace =
        ((t*p^2 : ℕ) : ℝ) * ((S.map v)⁻¹ * φ.map v).trace := by
      change ((S.map v)⁻¹ * (((scale : F) • φ).map v)).trace = _
      rw [Matrix.map_smul_ringHom, map_ratCast, Matrix.mul_smul, trace_smul, smul_eq_mul]
      simp only [scale, Rat.cast_natCast]
    simp only [Metric.ofE, Metric.ofReal]
    rw [Finset.sum_congr rfl (fun v _ => entries v), ← Finset.mul_sum]
    exact (mul_comm ..).le.trans ((le_div_iff₀ ap).1 (by simpa only [div_div] using trace))

/-- The prime-power sampling instance gives the local tail estimate
after decoding its integer output. -/
theorem primePowerInstOn_tail (root : IsPrimitiveRoot ζ (p ^ (a+1))) (odd : p ≠ 2)
    (ht : 0 < t) (clears : ∀ x : 𝓞 F, IsIntegral ℤ ((t : ℚ) * tr (x : F))) {D : ℕ}
    {M : HermitianLattice F ι} [M.Full] {φ S : Matrix ι ι F}
    (integral : M.HasIntegralValues φ) (pos : TotPos φ) (width : TotPos S)
    (trace : ∑ v : Place F, ((S.map v)⁻¹ * φ.map v).trace ≤ 1/(2^6*((t*p^2 : ℕ) : ℝ)))
    {e : Fin D → ι → F} (he : IsZBasis (sharpMod M.carrierModule) e)
    (c : ι → F) (eighth : Bool) (v : Place F) (z : ι → ℂ) {x : ℝ} (hx : 1 ≤ x) :
    (primePowerInstOn (t*p^2) e φ S c eighth).law.prob {y |
      ¬ ‖complexValue (atPlace v (ofCoordsOn e y - c)) z‖^2 ≤
        x * finrank ℚ F * hermitianProduct (S.map v) z} ≤ 5 * Real.exp (-x) := by
  let events : Set (ι → F) := {w |
    ¬ ‖complexValue (atPlace v (w - c)) z‖^2 ≤ x * finrank ℚ F * hermitianProduct (S.map v) z}
  change (primePowerInstOn (t*p^2) e φ S c eighth).law.prob {y | ofCoordsOn e y ∈ events} ≤ _
  rw [primePowerInstOn_law he (t*p^2) φ width c eighth events]
  have mass := primePowerSharpMass_le (M := M) root odd ht clears integral pos width trace
  simpa only [events, Set.mem_ofPred_eq, map_sub, Metric.ofE, Metric.ofReal] using
    dualModLaw_tail_of_mass mass (fun v => atPlace v c) v z hx

variable {ι' υ α : Type} {τ : α → Type} [Fintype ι'] [Fintype υ] [Fintype α]
    [LinearOrder α] [OrderBot α] [DecidableEq ι'] [∀ a, Fintype (τ a)]
    {C : Calculus F ι ι' υ α τ}

set_option maxHeartbeats 1500000 in
/-- The exact norm test for a reduced shear accepts with probability at
least 15/16 under the ideal Gaussian law. -/
theorem primePowerImprovementTail_reject (root : IsPrimitiveRoot ζ (p ^ (a+1)))
    (odd : p ≠ 2) (ht : 0 < t) (clears : ∀ x : 𝓞 F, IsIntegral ℤ ((t : ℚ) * tr (x : F)))
    (valid : C.Valid)
    {Θ : ℕ} (hΘ : 0 < Θ) {s : ℚ} (hs : 0 < s)
    {q G : Matrix ι ι F} {χ : ι → F}
    (quadric : PeriodQuadricResult C Θ (periodQuadricLevel Θ s) (periodQuadricCenterScale Θ s) χ q G)
    (large : 2048*((t*p^2 : ℕ) : ℝ)*(finrank ℚ F : ℝ)^2 ≤ 9 * (Θ : ℝ))
    (tailBudget : 2 ^ (2*C.t) * Real.log (80 * (finrank ℚ F : ℝ) * C.nZ) *
      (128*((t*p^2 : ℕ) : ℝ)*(finrank ℚ F : ℝ)^2) ≤ Θ)
    {D : ℕ} {e : Fin D → ι → F} (he : IsZBasis (sharpMod C.L.carrierModule) e) :
    let μ := periodQuadricRoot Θ s
    let Φ := primePowerShearWidth (t*p^2) G χ
    let B := primePowerShearBase (t*p^2) G
    (primePowerInstOn (t*p^2) e (q + sqf χ) Φ 0 true).law.prob {y |
      ¬ AbsLe (C.lift₀ (circ B χ (ofCoordsOn e y))) ((((Θ : ℚ)*μ : ℚ) : F) • C.L'.T)} ≤ 1/16 := by
  classical
  let N := finrank ℚ F
  let P := primePowerShearBase (t*p^2) G
  let Φ := primePowerShearWidth (t*p^2) G χ
  let Q := q + sqf χ
  let J := primePowerInstOn (t*p^2) e Q Φ 0 true
  let μ := periodQuadricRoot Θ s
  let lam := periodQuadricLevel Θ s
  let x := Real.log (80 * (N : ℝ) * C.nZ)
  let b : ℝ := ((Θ : ℚ)*μ : ℚ) / 2 ^ C.t
  let ρ : ℚ := (Θ : ℚ)*μ
  let variance : ℝ := 128*((t*p^2 : ℕ) : ℝ)*(N : ℝ)*(Θ : ℝ)*(lam : ℝ)
  have : C.L.toHermitianLattice.Full := C.L.full
  have scalePos : 0 < t*p^2 := Nat.mul_pos ht (pow_pos hp.out.pos _)
  obtain ⟨nz, _, int, qPos, wPos, tr⟩ := primePowerQuadricShear_valid valid scalePos hΘ hs large quadric
  have trace : ∑ v : Place F, ((Φ.map v)⁻¹ * Q.map v).trace ≤ 1/(2^6*((t*p^2 : ℕ) : ℝ)) := by
    have scaleR : (0 : ℝ) < ((t*p^2 : ℕ) : ℝ) := by exact_mod_cast scalePos
    refine tr.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  obtain ⟨_, hlam, hI, _, _, _⟩ := periodQuadricScales_spec hΘ hs
  have hΘq : (0 : ℚ) < Θ := Nat.cast_pos.2 hΘ
  have hμ : 0 < μ := pos_of_mul_pos_right hI (pow_nonneg hΘq.le _)
  have hρ : 0 < ρ := mul_pos hΘq hμ
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hNP : 0 < N := finrank_pos
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast (Nat.succ_le_iff.2 hNP)
  have hm : (1 : ℝ) ≤ C.nZ := by exact_mod_cast valid.one_le_nZ
  have hx : 1 ≤ x := by
    dsimp [x]
    have bound : (80 : ℝ) ≤ 80 * N * C.nZ := by nlinarith [mul_nonneg (sub_nonneg.2 hN) (sub_nonneg.2 hm)]
    have hlog : (1 : ℝ) ≤ Real.log 80 := by interval
    exact hlog.trans (Real.log_le_log (by norm_num) bound)
  have pPos (v : Place F) : (P.map v).PosDef := by
    rw [primePowerShearBase_map]
    exact (quadric.trace.pos v).smul (by positivity)
  obtain ⟨Z,hZ,hPass⟩ := valid.net.exists_points
  choose proj projBound projValue using fun v : Place F =>
    periodCircProjectedTail (pPos v) (mt (atPlace_eq_zero v).1 nz)
      (primePowerShearVariance (t*p^2) N : ℝ)
  have size : (Fintype.card ((v : Place F) × Z v) : ℝ) ≤ (N : ℝ)*C.nZ := by
    simp only [Fintype.card_sigma, Fintype.card_coe, Nat.cast_sum]
    refine (Finset.sum_le_sum fun v _ => (hZ v).2).trans_eq ?_
    simp [card_place, N]
  have tail (a : (v : Place F) × Z v) :=
    primePowerInstOn_tail root odd ht clears int qPos wPos trace he (0 : ι → F) true a.1 (proj a.1 a.2.1) hx
  have projMass (v : Place F) (z : ι → ℂ) (hz : z ∈ Z v) :
      hermitianProduct (Φ.map v) (proj v z) ≤ variance := by
    rw [primePowerShearWidth_map]
    apply (projBound v z).trans
    rw [primePowerShearBase_map, hermitianProduct_smul]
    have le : hermitianProduct (G.map v) z ≤ (((Θ : ℚ)*lam : ℚ) : ℝ) :=
      quadric.trace.herm_le ((hZ v).1 hz)
    push_cast at le ⊢
    dsimp [variance]
    exact (mul_le_mul_of_nonneg_left le (by positivity)).trans_eq (by
      simp only [Nat.cast_mul, Nat.cast_pow, N]
      ring)
  have each (y : Fin D → ℤ) (v : Place F) (z : ι → ℂ) (hz : z ∈ Z v)
      (test : ‖complexValue (atPlace v (ofCoordsOn e y - 0)) (proj v z)‖^2 ≤
        x*N*hermitianProduct (Φ.map v) (proj v z)) :
      ‖complexValue (atPlace v (circ P χ (ofCoordsOn e y))) z‖ ≤ b := by
    apply le_of_sq_le_sq _ hb
    simp only [sub_zero] at test
    have circEq : atPlace v (circ P χ (ofCoordsOn e y)) =
        circ (P.map v) (atPlace v χ) (atPlace v (ofCoordsOn e y)) :=
      comp_circ v P χ _
    rw [circEq, projValue]
    apply test.trans ((mul_le_mul_of_nonneg_left (projMass v z hz) (by positivity)).trans _)
    have bEq : b^2 * 2^(2*C.t) = (Θ : ℝ)*((Θ : ℝ)*(lam : ℝ)) := by
      dsimp [b, lam, periodQuadricLevel, μ]
      push_cast
      have pp : ((2 : ℝ)^C.t)^2 = (2 : ℝ)^(2*C.t) := by rw [← pow_mul, Nat.mul_comm]
      rw [div_pow, pp, div_mul_cancel₀ _ (by positivity)]
      ring
    apply (le_of_mul_le_mul_right (a := 2^(2*C.t)) ?_ (by positivity))
    rw [bEq]
    calc
      _ = (2^(2*C.t)*x*(128*((t*p^2 : ℕ) : ℝ)*(N : ℝ)^2)) * ((Θ : ℝ)*(lam : ℝ)) := by dsimp [variance]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right tailBudget (by positivity)
  change J.law.prob _ ≤ _
  refine (PMF.pr_le_sum_of_subset (E := fun a : (v : Place F) × Z v => {y |
    ¬ ‖complexValue (atPlace a.1 (ofCoordsOn e y - 0)) (proj a.1 a.2.1)‖^2 ≤
        x*N*hermitianProduct (Φ.map a.1) (proj a.1 a.2.1)}) _ ?_).trans
    ((Finset.sum_le_sum fun a _ => tail a).trans ?_)
  · intro y h
    by_contra! ok
    apply h
    have bEq : b * (2 : ℝ)^C.t ≤ ρ := by
      dsimp [b, ρ]
      rw [div_mul_cancel₀ _ (by positivity)]
    exact hPass b ρ _ hb bEq fun v z hz' => each y v z hz' (le_of_not_gt (ok ⟨v,z,hz'⟩))
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    calc
      _ ≤ (N : ℝ)*C.nZ*(5*Real.exp (-x)) := by gcongr
      _ = 1/16 := by
        rw [show x = Real.log (80*(N : ℝ)*C.nZ) from rfl, Real.exp_neg, Real.exp_log (by positivity)]
        field_simp
        norm_num

end PrimeFiltration
