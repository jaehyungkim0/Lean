import PrimeFiltration.PeriodImprovementSamplerValid
import PrimeFiltration.PeriodGaussianTail

namespace PrimeFiltration.OneField
open QL QL.Descent Matrix NumberField Module
open scoped MatrixOrder

/-- Projecting a complex evaluation vector off the shear axis removes the
exceptional contribution to the sampling variance. -/
theorem periodCircProjectedTail {ι : Type} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℝ} {χ : ι → ℝ} (hP : P.PosDef) (hχ : χ ≠ 0) (σ : ℝ) (z : ι → ℂ) :
    ∃ z', hermitianProduct (stretch P χ σ) z' ≤ hermitianProduct P z ∧
      ∀ ξ, ‖complexValue (circ P χ ξ) z‖ ^ 2 = ‖complexValue ξ z'‖ ^ 2 := by
  let π (x : ι → ℝ) := x - (χ ⬝ᵥ x) • axis P χ
  have key x : π x ⬝ᵥ stretch P χ σ *ᵥ π x ≤ x ⬝ᵥ P *ᵥ x :=
    (quad_proj hP hχ σ x).trans_le (sub_le_self _ (mul_nonneg (axisVal_pos hP hχ).le (sq_nonneg _)))
  refine ⟨fun i => ⟨π (fun i => (z i).re) i, π (fun i => (z i).im) i⟩, ?_, fun ξ => ?_⟩
  · rw [hermitianProduct_eq, hermitianProduct_eq]
    exact add_le_add (key _) (key _)
  · rw [normSq_complexValue, normSq_complexValue, circ_dot, circ_dot]

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
  [IsCyclotomicExtension {p} ℚ K] {ζ : K} {E : IntermediateField ℚ K} [IsTotallyReal E]
  {ι ι' υ α : Type} {τ : α → Type} [Fintype ι] [Fintype ι'] [Fintype υ] [Fintype α]
  [LinearOrder α] [OrderBot α] [DecidableEq ι] [DecidableEq ι'] [∀ a, Fintype (τ a)]
  {C : Calculus E ι ι' υ α τ}

set_option maxHeartbeats 1500000 in
/-- The exact norm test for a reduced shear accepts with probability at
least 15/16 under the ideal Gaussian law. -/
theorem periodImprovementTail_reject (hz : IsPrimitiveRoot ζ p) (valid : C.Valid)
    {Θ : ℕ} (hΘ : 0 < Θ) {s : ℚ} (hs : 0 < s)
    {q G : Matrix ι ι E} {χ : ι → E}
    (quadric : PeriodQuadricResult C Θ (periodQuadricLevel Θ s) (periodQuadricCenterScale Θ s) χ q G)
    (large : 2048*(p : ℝ)^2*(finrank ℚ E : ℝ)^2 ≤ 9 * (Θ : ℝ))
    (tailBudget : 2 ^ (2*C.t) * Real.log (80 * (finrank ℚ E : ℝ) * C.nZ) *
      (128*(p : ℝ)^2*(finrank ℚ E : ℝ)^2) ≤ Θ)
    {D : ℕ} {e : Fin D → ι → E} (he : IsZBasis (sharpMod C.L.carrierModule) e) :
    let μ := periodQuadricRoot Θ s
    let Φ := periodShearWidth p G χ
    let B := periodShearBase p G
    (periodInstOn p e (q + sqf χ) Φ 0 true).law.prob {y |
      ¬ AbsLe (C.lift₀ (circ B χ (ofCoordsOn e y))) ((((Θ : ℚ)*μ : ℚ) : E) • C.L'.T)} ≤ 1/16 := by
  classical
  let N := finrank ℚ E
  let P := periodShearBase p G
  let Φ := periodShearWidth p G χ
  let Q := q + sqf χ
  let J := periodInstOn p e Q Φ 0 true
  let μ := periodQuadricRoot Θ s
  let lam := periodQuadricLevel Θ s
  let x := Real.log (80 * (N : ℝ) * C.nZ)
  let b : ℝ := ((Θ : ℚ)*μ : ℚ) / 2 ^ C.t
  let ρ : ℚ := (Θ : ℚ)*μ
  let variance : ℝ := 128*(p : ℝ)^2*(N : ℝ)*(Θ : ℝ)*(lam : ℝ)
  have : C.L.toHermitianLattice.Full := C.L.full
  have hp := (Fact.out : p.Prime).pos
  obtain ⟨nz, _, int, qPos, wPos, tr⟩ := periodQuadricShear_valid valid hp hΘ hs large quadric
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
  have pPos (v : Place E) : (P.map v).PosDef := by
    rw [periodShearBase_map]
    exact (quadric.trace.pos v).smul (by positivity)
  obtain ⟨Z,hZ,hPass⟩ := valid.net.exists_points
  choose proj projBound projValue using fun v : Place E =>
    periodCircProjectedTail (pPos v) (mt (atPlace_eq_zero v).1 nz)
      (periodShearVariance p N : ℝ)
  have size : (Fintype.card ((v : Place E) × Z v) : ℝ) ≤ (N : ℝ)*C.nZ := by
    simp only [Fintype.card_sigma, Fintype.card_coe, Nat.cast_sum]
    refine (Finset.sum_le_sum fun v _ => (hZ v).2).trans_eq ?_
    simp [card_place, N]
  have tail (a : (v : Place E) × Z v) :=
    periodInstOn_tail hz int qPos wPos tr he (0 : ι → E) true a.1 (proj a.1 a.2.1) hx
  have projMass (v : Place E) (z : ι → ℂ) (hz : z ∈ Z v) :
      hermitianProduct (Φ.map v) (proj v z) ≤ variance := by
    rw [periodShearWidth_map]
    apply (projBound v z).trans
    rw [periodShearBase_map, hermitianProduct_smul]
    have le : hermitianProduct (G.map v) z ≤ (((Θ : ℚ)*lam : ℚ) : ℝ) :=
      quadric.trace.herm_le ((hZ v).1 hz)
    push_cast at le ⊢
    dsimp [variance]
    exact (mul_le_mul_of_nonneg_left le (by positivity)).trans_eq (by ring)
  have each (y : Fin D → ℤ) (v : Place E) (z : ι → ℂ) (hz : z ∈ Z v)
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
      _ = (2^(2*C.t)*x*(128*(p : ℝ)^2*(N : ℝ)^2)) * ((Θ : ℝ)*(lam : ℝ)) := by dsimp [variance]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right tailBudget (by positivity)
  change J.law.prob _ ≤ _
  refine (PMF.pr_le_sum_of_subset (E := fun a : (v : Place E) × Z v => {y |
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

end PrimeFiltration.OneField
