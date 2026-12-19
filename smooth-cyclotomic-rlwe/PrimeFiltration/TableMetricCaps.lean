import PrimeFiltration.PrimePowerLatticeAnswer
import PrimeFiltration.SmoothTotientTowerForm
import QL.LinAlg.Positive.Complex

namespace PrimeFiltration
open QL QL.Descent Module NumberField Matrix Finset OneField
open scoped MatrixOrder

/-- Compute a rational bound on a scaled local metric diagonal and a
rational bound on the coordinate one-norm of its unit vectors. -/
noncomputable def tableMetricCaps {n r : ℕ} (p : ℕ) (b : ℚ) (T : Fin n → Fin n → Fin n → ℚ)
    (I B : Matrix (Fin r) (Fin r) (Fin n → ℚ)) : ℚ × ℚ :=
  (b * p * ∑ j, ∑ a, |B j j a|, (r : ℚ) / periodMetricLowerWithIdentity T I B + 1)

theorem tableMetricCaps_poly {Γ : Ctx} {n r p : Γ.ι → ℕ} {b : Γ.ι → ℚ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {I B : ∀ i, Matrix (Fin (r i)) (Fin (r i)) (Fin (n i) → ℚ)}
    (hp : Poly Γ p) (hb : Poly Γ b) (hn : PolyU Γ n) (hr : PolyU Γ r)
    (hT : Poly Γ T) (hI : Poly Γ I) (hB : Poly Γ B) :
    Poly Γ fun i => tableMetricCaps (p i) (b i) (T i) (I i) (B i) := by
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
    ((hr.toPoly.rat_natCast.rat_div (periodMetricLowerWithIdentity_poly hn hr hT hI hB)).rat_add (Poly.const (1 : ℚ)))


theorem tableMetricCaps_spec {p n r : ℕ} {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    {θ : Basis (Fin n) ℚ F} {T : Fin n → Fin n → Fin n → ℚ}
    (basisBound : ∀ (v : Place F) a, |v (θ a)| ≤ (p : ℝ)) (hT : IsMultiplicationTable θ T)
    (I B : Matrix (Fin r) (Fin r) (Fin n → ℚ)) (identity : I.map θ.equivFun.symm = 1)
    (positive : ∀ v : Place F, ((B.map θ.equivFun.symm).map v).PosDef) (b : ℚ) (hb : 0 ≤ b) :
    let (G,M) := tableMetricCaps p b T I B
    0 ≤ G ∧ 0 ≤ M ∧
      (∀ (v : Place F) j, (b : ℝ) * ((B.map θ.equivFun.symm).map v) j j ≤ (G : ℝ)) ∧
      ∀ (v : Place F) z, hermitianProduct ((B.map θ.equivFun.symm).map v) z = 1 →
        ∑ j, ‖z j‖ ≤ (M : ℝ) := by
  let τ := periodMetricLowerWithIdentity T I B
  classical
  let places : Fin n ≃ Place F := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, card_place, finrank_eq_card_basis θ, Fintype.card_fin])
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
    have evalBound : ((B.map θ.equivFun.symm).map v) j j ≤ (p : ℝ) * ∑ a, |(c a : ℝ)| := by
      rw [ev]
      refine (le_abs_self _).trans ((abs_sum_le_sum_abs ..).trans ?_)
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul, mul_comm (p : ℝ)]
      exact mul_le_mul_of_nonneg_left (basisBound v _) (abs_nonneg _)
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
    simpa only [tableMetricCaps, Rat.cast_add, Rat.cast_div, Rat.cast_natCast, Rat.cast_one] using
      unitBound.trans coarse

noncomputable def tableLatticeIdentity {n r : ℕ} (T : Fin n → Fin n → Fin n → ℚ) : Matrix (Fin r) (Fin r) (Fin n → ℚ) :=
  of fun u v i => if u = v then tableUnit T i else 0

theorem tableLatticeIdentity_poly {Γ : Ctx} {n r : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    (hn : PolyU Γ n) (hr : PolyU Γ r) (hT : Poly Γ T) :
    Poly Γ fun i => (tableLatticeIdentity (T i) : Matrix (Fin (r i)) (Fin (r i)) (Fin (n i) → ℚ)) := by
  let er := PolyEnum.fin hr
  apply Poly.lam er
  apply Poly.lam er.weaken
  apply Poly.lam (PolyEnum.fin hn).weaken.weaken
  simp only [tableLatticeIdentity, of_apply]
  have one := tableUnit_poly hn hT
  exact Poly.ite' (Poly.eq Poly.var.weaken.weaken Poly.var.weaken)
    (one.weaken.weaken.weaken.app Poly.var) (Poly.const 0)

theorem tableLatticeIdentity_correct {n r : ℕ} {F : Type} [Field F] [NumberField F]
    {θ : Basis (Fin n) ℚ F} {T : Fin n → Fin n → Fin n → ℚ} (hT : IsMultiplicationTable θ T) :
    (tableLatticeIdentity T : Matrix (Fin r) (Fin r) (Fin n → ℚ)).map θ.equivFun.symm = 1 := by
  ext i j
  by_cases h : i = j
  · subst j
    simpa only [tableLatticeIdentity, Matrix.map_apply, Matrix.of_apply, ite_true, Matrix.one_apply_eq,
      tableUnit_correct hT] using θ.equivFun.symm_apply_apply (1 : F)
  · simp only [tableLatticeIdentity, Matrix.map_apply, Matrix.of_apply, ite_eq_right h, Matrix.one_apply_ne h]
    exact θ.equivFun.symm.map_zero

end PrimeFiltration
