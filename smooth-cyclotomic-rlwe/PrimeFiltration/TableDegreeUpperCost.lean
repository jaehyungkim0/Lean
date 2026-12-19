import PrimeFiltration.PeriodDegreeUpperBound
import QL.P01.Counts.Elementary.Numbers

namespace PrimeFiltration.OneField

open QL QL.P01 QL.Euclid Matrix Module NumberField Real

private theorem tableDegree_le_of_covol_lower {n δ : ℕ} {E : Type} [Field E] [NumberField E] [IsTotallyReal E] (U : HermitianLattice E (Fin δ))
    (Y : U.Saturated) (degree : finrank ℚ E = n) {a m : ℕ}
    (disc : |(NumberField.discr E : ℝ)| ≤ 2 ^ m)
    (low : ((2 : ℝ)^a)⁻¹ ^ (moduleRank Y.1 * n) ≤ U.metric.covol Y.1 ^ 2) :
    U.metric.degree Y.1 ≤ δ*(m+a) := by
  have npos : 0 < n := by rw [← degree]; exact finrank_pos
  have hn : 1 ≤ (n : ℝ) := by exact_mod_cast npos
  have rn : 0 ≤ (moduleRank Y.1 : ℝ) := by positivity
  have rank : (moduleRank Y.1 : ℝ) ≤ δ := by exact_mod_cast (by simpa using moduleRank_le_card Y.1 : moduleRank Y.1 ≤ δ)
  have fg := U.fg_of_le Y.2.le
  have icpos : 0 < intCovol E := intCovol_pos
  have ic : intCovol E ^ 2 ≤ 2 ^ m := by
    unfold intCovol
    rw [Real.sq_sqrt (by positivity), degree]
    exact (div_le_self (abs_nonneg _) (one_le_pow₀ hn)).trans disc
  have iclog := Real.log_le_log (sq_pos_of_pos icpos) ic
  rw [Real.log_pow, Real.log_pow] at iclog
  have l21 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have iclog' : Real.log (intCovol E) ≤ m := by
    norm_num at iclog
    nlinarith only [iclog, mul_le_mul_of_nonneg_left l21 (Nat.cast_nonneg m), Nat.cast_nonneg (α := ℝ) m]
  have cvlog := Real.log_le_log (by positivity) low
  rw [Real.log_pow, Real.log_inv, Real.log_pow, Real.log_pow] at cvlog
  push_cast at cvlog
  have cvlog' : -((moduleRank Y.1 : ℝ)*n*a) ≤ Real.log (U.metric.covol Y.1) := by
    have nonneg : 0 ≤ (moduleRank Y.1 : ℝ)*n*a := by positivity
    have b := mul_le_mul_of_nonneg_left l21 nonneg
    nlinarith only [cvlog, b, nonneg]
  rw [U.metric.deg_eq_covol fg, degree, div_le_iff₀ (Nat.cast_pos.2 npos)]
  calc
    _ ≤ (moduleRank Y.1 : ℝ)*m + (moduleRank Y.1 : ℝ)*n*a := by
      linarith [mul_le_mul_of_nonneg_left iclog' rn]
    _ ≤ (δ : ℝ)*n*(m+a) := by
      nlinarith only [mul_le_mul_of_nonneg_right rank (show 0 ≤ (m : ℝ) by positivity),
        mul_le_mul_of_nonneg_right rank (show 0 ≤ (n : ℝ)*a by positivity),
        mul_le_mul_of_nonneg_left hn (show 0 ≤ (δ : ℝ)*m by positivity)]
    _ = _ := by ring

set_option maxHeartbeats 1000000 in
/-- A single polynomial magnitude bound for all degree heights of
saturated subgroups of the presented lattice. -/
theorem writtenTableDegree_upper {Γ : Ctx} {n δ : Γ.ι → ℕ}
    {F : Γ.ι → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)] [∀ i, IsTotallyReal (F i)]
    {θ : ∀ i, Basis (Fin (n i)) ℚ (F i)}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {U : ∀ i, HermitianLattice (F i) (Fin (δ i))}
    {x : ∀ i, WrittenLattice (n i) (δ i)}
    (hn : PolyU Γ n) (hδ : PolyU Γ δ) (hx : Poly Γ x)
    (hT : Poly Γ T) (ht : ∀ i, IsMultiplicationTable (θ i) (T i))
    (basis : ∀ i, Basis (Fin (n i)) ℤ (𝓞 (F i))) (hBasis : ∀ i j, (basis i j : F i) = θ i j)
    (enc : ∀ i, IsEncodingOf (θ i) (x i) (U i)) :
    ∃ B, PBd Γ B ∧ ∀ i (Y : (U i).Saturated), (U i).metric.degree Y.1 ≤ (B i : ℝ) := by
  let Q i := periodCoordinateGram (T i) (x i).2 (periodCarrierDenominator (x i))
  let m i := QL.leafCount (writtenPeriodDiscriminant (T i))
  have hQ := periodCoordinateGram_poly hn hδ hT hx.snd (periodCarrierDenominator_poly hδ hx)
  have hm : PBd Γ m := (writtenPeriodDiscriminant_poly hn hT).leafCount
  have pos i : (Q i).PosDef := periodCoordinateGram_posDef_of_table (ht i)
    (x i) (U i) (enc i) (periodCarrierDenominator_pos _)
  obtain ⟨a, ha, eigen⟩ := exists_eigen_ge hQ pos
  refine ⟨fun i => δ i * (m i + a i), hδ.bd.mul (hm.add ha), ?_⟩
  intro i Y
  have degree : finrank ℚ (F i) = n i := by simpa using finrank_eq_card_basis (θ i)
  have disc := congrArg (fun v : ℚ => (v : ℝ)) (writtenPeriodDiscriminant_eq_of_table (ht i) (basis i) (hBasis i))
  rw [Rat.cast_intCast] at disc
  have discLe : |(NumberField.discr (F i) : ℝ)| ≤ 2 ^ m i := by
    rw [← disc]
    exact cast_abs_le_of_leafCount le_rfl
  let read := periodReadTableau (θ i) (Equiv.refl (Fin (δ i)))
  have surj : Function.Surjective read := fun z => ⟨fun j => (θ i).equivFun (z j),
    funext fun j => (θ i).equivFun.symm_apply_apply (z j)⟩
  have maps := Submodule.map_comap_eq_of_surjective surj (Y.1.restrictScalars ℤ)
  let written : WrittenSaturated (θ i) (U i) := ⟨_,Y,maps⟩
  have lower := periodRelativeGroup_covol_lower_of_table (ht i) (x i) (U i) (enc i) written (a i) (eigen i)
  rw [written.read_eq Y maps] at lower
  simpa only [Nat.cast_mul, Nat.cast_add] using tableDegree_le_of_covol_lower (U i) Y degree discLe lower

end PrimeFiltration.OneField
