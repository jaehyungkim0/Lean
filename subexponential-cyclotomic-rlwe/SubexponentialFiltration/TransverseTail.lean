import SubexponentialFiltration.ShearSamplerSpec
import PrimeFiltration.PeriodImprovementTail
import PrimeFiltration.TableSamplerTail

namespace SubexponentialFiltration

open QL QL.P01 QL.Descent Matrix Module NumberField PrimeFiltration OneField
open scoped MatrixOrder ENNReal

variable {m : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] [NeZero m] {K : Type} [Field K] [NumberField K]
  [IsCyclotomicExtension {m} ℚ K] {ζ : K} {F : IntermediateField ℚ K} [IsTotallyReal F]
  {M : NLat F ι}

/-- A finite simultaneous test for the transverse part of the ideal shear
draw. Its variance depends on the majorizer, with no dependence on either
the shear aspect ratio or an absolute bound for the functional. -/
theorem independentShearTail_ideal (root : IsPrimitiveRoot ζ m)
    {D : ℕ} {e : Fin D → ι → F}
    (he : IsZBasis (sharpMod M.carrierModule) e)
    {q G : Matrix ι ι F} {χ : ι → F}
    {c : ℚ} (hc : 0 ≤ c) (hc₁ : c ≤ 1)
    (gPos : TotPos G) (nz : χ ≠ 0) (int : M.HasIntegralValues q)
    (mem : χ ∈ dualModule M.carrierModule) (pos : TotPos (q + (c : F) • sqf χ))
    (trace : let d := finrank ℚ F*m^2
      ∑ v : Place F, (((primePowerShearBase d G).map v)⁻¹ *
        (q + (c : F) • sqf χ).map v).trace ≤ 1/(128*(d : ℝ)))
    (axisBound : let d := finrank ℚ F*m^2
      ∀ v : Place F, axisVal ((primePowerShearBase d G).map v) (atPlace v χ) ≤
        (primePowerShearVariance d (finrank ℚ F) : ℝ))
    (Z : Place F → Finset (ι → ℂ)) {k : ℕ} (hk : 1 ≤ k)
    (card : ∀ v, (Z v).card ≤ k)
    {w b : ℝ} (_hw : 0 ≤ w) (hb : 0 ≤ b)
    (energy : ∀ v z, z ∈ Z v → hermitianProduct (G.map v) z ≤ w)
    (budget : Real.log (80 * (finrank ℚ F : ℝ) * k) *
        (128 * ((finrank ℚ F*m^2 : ℕ) : ℝ) * (finrank ℚ F : ℝ)^2 * w) ≤ b^2) :
    let d := finrank ℚ F*m^2
    let P := primePowerShearBase d G
    let Φ := primePowerShearWidth d G χ
    (primePowerInstOn d e (q + sqf χ) Φ 0 true).law.prob
      {y | ∃ v z, z ∈ Z v ∧
        b < ‖complexValue (atPlace v (circ P χ (ofCoordsOn e y))) z‖} ≤ 1/16 := by
  classical
  intro d P Φ
  let N := finrank ℚ F
  let Q := q + sqf χ
  let J := primePowerInstOn d e Q Φ 0 true
  let x := Real.log (80 * (N : ℝ) * k)
  have hd : 0 < d := Nat.mul_pos finrank_pos (pow_pos (NeZero.pos m) _)
  obtain ⟨qint, qPos, wPos, tr⟩ :=
    shearSampler_covariance (M := M.toHermitianLattice) hd hc hc₁ gPos nz int mem pos trace axisBound
  have pPos (v : Place F) : (P.map v).PosDef := by
    rw [primePowerShearBase_map]
    have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr finrank_pos
    exact (gPos v).smul (Nat.cast_pos.mpr (Nat.mul_pos (Nat.mul_pos (by decide) hd) (Nat.cast_pos.mp hNR)))
  choose proj projBound projValue using fun v : Place F =>
    periodCircProjectedTail (pPos v) (mt (atPlace_eq_zero v).1 nz)
      (primePowerShearVariance d N : ℝ)
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast Nat.succ_le_of_lt (finrank_pos (R := ℚ) (M := F))
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hx : 1 ≤ x := by
    have bound : (80 : ℝ) ≤ 80 * N * k := by
      have := one_le_mul_of_one_le_of_one_le hN hkR
      linarith only [show (80 : ℝ) * 1 ≤ 80 * (N*k) from mul_le_mul_of_nonneg_left this (by norm_num)]
    exact (show (1 : ℝ) ≤ Real.log 80 by interval).trans (Real.log_le_log (by norm_num) bound)
  have size : (Fintype.card ((v : Place F) × Z v) : ℝ) ≤ (N : ℝ)*k := by
    simp only [Fintype.card_sigma, Fintype.card_coe, Nat.cast_sum]
    have cardR (v : Place F) : ((Z v).card : ℝ) ≤ (k : ℝ) := by exact_mod_cast card v
    exact (Finset.sum_le_sum fun v _ => cardR v).trans_eq (by simp [card_place, N])
  have tail (a : (v : Place F) × Z v) :=
    tableInstOn_tail (NeZero.pos m) (fun _ ha => cyclotomic_smul_mem_of_mem_sharpMod root F ha)
      finrank_pos (degree_mul_normalizedTrace_integral F) qint qPos wPos tr he
      (0 : ι → F) true a.1 (proj a.1 a.2.1) hx
  have each (y : Fin D → ℤ) (v : Place F) (z : ι → ℂ) (hz : z ∈ Z v)
      (test : ‖complexValue (atPlace v (ofCoordsOn e y - 0)) (proj v z)‖^2 ≤
        x*N*hermitianProduct (Φ.map v) (proj v z)) :
      ‖complexValue (atPlace v (circ P χ (ofCoordsOn e y))) z‖ ≤ b := by
    apply le_of_sq_le_sq _ hb
    simp only [sub_zero] at test
    have circEq : atPlace v (circ P χ (ofCoordsOn e y)) =
        circ (P.map v) (atPlace v χ) (atPlace v (ofCoordsOn e y)) := comp_circ v P χ _
    rw [circEq, projValue]
    have bd : hermitianProduct (Φ.map v) (proj v z) ≤ (↑(128*d*N) : ℝ) * w := by
      rw [primePowerShearWidth_map]
      apply (projBound v z).trans
      rw [primePowerShearBase_map, hermitianProduct_smul]
      exact mul_le_mul_of_nonneg_left (energy v z hz) (Nat.cast_nonneg _)
    refine test.trans ((mul_le_mul_of_nonneg_left bd (by positivity)).trans ?_)
    calc
      _ = x * (128 * (d : ℝ) * (N : ℝ)^2 * w) := by push_cast; ring
      _ ≤ _ := budget
  change J.law.prob _ ≤ _
  refine (PMF.pr_le_sum_of_subset (E := fun a : (v : Place F) × Z v => {y |
    ¬ ‖complexValue (atPlace a.1 (ofCoordsOn e y - 0)) (proj a.1 a.2.1)‖^2 ≤
      x*N*hermitianProduct (Φ.map a.1) (proj a.1 a.2.1)}) _ ?_).trans
    ((Finset.sum_le_sum fun a _ => tail a).trans ?_)
  · rintro y ⟨v,z,hz,large⟩
    exact ⟨⟨v,z,hz⟩, fun h => large.not_ge (each y v z hz h)⟩
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    calc
      _ ≤ (N : ℝ)*k*(5*Real.exp (-x)) := by gcongr
      _ = 1/16 := by
        rw [show x = Real.log (80*(N : ℝ)*k) from rfl, Real.exp_neg, Real.exp_log (by positivity)]
        field_simp
        norm_num

end SubexponentialFiltration
