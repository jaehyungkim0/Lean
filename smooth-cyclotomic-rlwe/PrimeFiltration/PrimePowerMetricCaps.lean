import PrimeFiltration.PrimePowerLatticeAnswer
import PrimeFiltration.PrimePowerRounding
import QL.LinAlg.Positive.Complex

namespace PrimeFiltration
open QL QL.Descent Module NumberField Matrix Finset OneField
open scoped MatrixOrder

/-- Compute a rational bound on a scaled local metric diagonal and a
rational bound on the coordinate one-norm of its unit vectors. -/
noncomputable def primePowerMetricCaps {n r : ℕ} (p : ℕ) (b : ℚ) (T : Fin n → Fin n → Fin n → ℚ)
    (B : Matrix (Fin r) (Fin r) (Fin n → ℚ)) : ℚ × ℚ :=
  (b * p * ∑ j, ∑ a, |B j j a|, (r : ℚ) / periodMetricLowerWithIdentity T (primePowerLatticeIdentity T) B + 1)

theorem primePowerMetricCaps_poly {Γ : Ctx} {n r p : Γ.ι → ℕ} {b : Γ.ι → ℚ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {B : ∀ i, Matrix (Fin (r i)) (Fin (r i)) (Fin (n i) → ℚ)}
    (hp : Poly Γ p) (hb : Poly Γ b) (hn : PolyU Γ n) (hr : PolyU Γ r)
    (hT : Poly Γ T) (hB : Poly Γ B) :
    Poly Γ fun i => primePowerMetricCaps (p i) (b i) (T i) (B i) := by
  have rEnum := PolyEnum.fin hr
  have nEnum := PolyEnum.fin hn
  have total : Poly Γ fun i => ∑ j, ∑ a, |B i j j a| := by
    apply Poly.finset_sum (Poly.const (1 : ℚ)) (Poly.finset_univ rEnum)
    let Δ := Γ.ext (fun i => Fin (r i)) fun _ j => j ∈ Finset.univ
    have j : Poly Δ fun u => u.2.1 := Poly.var
    have row := (hB.weaken.app j).app j
    apply Poly.finset_sum (Poly.const (1 : ℚ)) (Poly.finset_univ nEnum.weaken)
    exact (row.weaken.app Poly.var).rat_abs
  exact ((hb.rat_mul hp.rat_natCast).rat_mul total).mk
    ((hr.toPoly.rat_natCast.rat_div (periodMetricLowerWithIdentity_poly hn hr hT (primePowerLatticeIdentity_poly hn hr hT) hB)).rat_add (Poly.const (1 : ℚ)))

variable {p n r : ℕ} [NeZero p] {K : Type} [Field K] [NumberField K]
    {ζ : K} {F : IntermediateField ℚ K} [IsTotallyReal F]
    {θ : Basis (Fin n) ℚ F} {A : Fin n → Finset (ZMod p)}
    {T : Fin n → Fin n → Fin n → ℚ}

/-- Both computed caps have the metric-only semantics used by the sketch
budget theorem. The comparison metric may be over any real period field. -/
theorem primePowerMetricCaps_spec (hz : IsPrimitiveRoot ζ p) (pres : IsPrimePowerPeriodPresentation ζ F θ A)
    (hT : IsMultiplicationTable θ T)
    (hOne : θ.equivFun.symm (fun i => (primePowerUnitRow T i : ℚ)) = 1)
    (B : Matrix (Fin r) (Fin r) (Fin n → ℚ))
    (positive : ∀ v : Place F, ((B.map θ.equivFun.symm).map v).PosDef) (b : ℚ) (hb : 0 ≤ b) :
    let (G,M) := primePowerMetricCaps p b T B
    0 ≤ G ∧ 0 ≤ M ∧
      (∀ (v : Place F) j, (b : ℝ) * ((B.map θ.equivFun.symm).map v) j j ≤ (G : ℝ)) ∧
      ∀ (v : Place F) z, hermitianProduct ((B.map θ.equivFun.symm).map v) z = 1 →
        ∑ j, ‖z j‖ ≤ (M : ℝ) := by
  let τ := periodMetricLowerWithIdentity T (primePowerLatticeIdentity T) B
  classical
  let places : Fin n ≃ Place F := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, card_place, finrank_eq_card_basis θ, Fintype.card_fin])
  have identity : (primePowerLatticeIdentity T : Matrix (Fin r) (Fin r) (Fin n → ℚ)).map
      θ.equivFun.symm = 1 := by
    apply Matrix.ext
    intro i j
    by_cases eq : i = j
    · subst j
      simpa only [primePowerLatticeIdentity, Matrix.of_apply, Matrix.map_apply, ite_true, Matrix.one_apply_eq]
        using hOne
    · simp only [primePowerLatticeIdentity, Matrix.of_apply, Matrix.map_apply,
        ite_eq_right eq, Matrix.one_apply_ne eq]
      exact θ.equivFun.symm.map_zero
  obtain ⟨τ_pos, bound⟩ := periodMetricLowerWithIdentity_spec hT places _ B identity positive
  have τr : (0 : ℝ) < τ := Rat.cast_pos.mpr τ_pos
  have b0 : (0 : ℝ) ≤ b := Rat.cast_nonneg.mpr hb
  have p0 : (0 : ℝ) ≤ p := by positivity
  refine ⟨by positivity, ?_, ?_, ?_⟩
  · change 0 ≤ (r : ℚ) / τ + 1
    positivity
  · intro v j
    let c := B j j
    have ev : ((B.map θ.equivFun.symm).map v) j j = ∑ a, (c a : ℝ) * v (θ a) := by
      simp [c, Basis.equivFun_symm_apply, Algebra.smul_def]
    have basisBound (a : Fin n) : |v (θ a)| ≤ (p : ℝ) :=
      (Finset.single_le_sum (fun i _ => abs_nonneg (v (θ i))) (mem_univ a)).trans (primePower_periodRowBound hz pres v)
    have evalBound : ((B.map θ.equivFun.symm).map v) j j ≤ (p : ℝ) * ∑ a, |(c a : ℝ)| := by
      rw [ev]
      refine (le_abs_self _).trans ((abs_sum_le_sum_abs ..).trans ?_)
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul, mul_comm (p : ℝ)]
      exact mul_le_mul_of_nonneg_left (basisBound _) (abs_nonneg _)
    have oneRow : (∑ a, |(c a : ℝ)|) ≤ ∑ j, ∑ a, |(B j j a : ℝ)| :=
      Finset.single_le_sum (fun j _ => Finset.sum_nonneg (fun a _ => abs_nonneg (B j j a : ℝ))) (mem_univ j)
    simp only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_sum, Rat.cast_abs]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (evalBound.trans (mul_le_mul_of_nonneg_left oneRow p0)) b0
  · intro v z hz
    have unitBound : ∑ a, ‖z a‖ ≤ √((r : ℝ) / τ) := by
      refine Real.le_sqrt_of_sq_le (sq_sum_le_card_mul_sum_sq.trans ?_)
      rw [← hermitianProduct_one (𝕜 := ℝ), Finset.card_univ, Fintype.card_fin, div_eq_mul_one_div]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg r)
      exact (le_div_iff₀' τr).2 (by simpa only [hz, hermitianProduct_smul] using hermitianProduct_mono (bound v) z)
    have coarse : √((r : ℝ) / τ) ≤ (r : ℝ) / τ + 1 := by
      have zero : 0 ≤ (r : ℝ) / τ := by positivity
      apply (Real.sqrt_le_left (by positivity)).2
      nlinarith [sq_nonneg ((r : ℝ) / τ)]
    simpa only [primePowerMetricCaps, Rat.cast_add, Rat.cast_div, Rat.cast_natCast, Rat.cast_one] using
      unitBound.trans coarse

end PrimeFiltration
