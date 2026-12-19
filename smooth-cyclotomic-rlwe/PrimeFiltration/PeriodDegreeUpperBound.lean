import PrimeFiltration.PeriodTermCost
import QL.Algo.Lattice.Given.Sizes

namespace PrimeFiltration.OneField

open QL QL.P01 QL.Euclid Matrix Module NumberField Real

variable {p n δ : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {E : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ E} {A : Fin n → Finset (ZMod p)} [IsTotallyReal E]

/-- Every saturated group can also be described in the written period coordinates. -/
noncomputable def writtenSaturatedCoords {U : HermitianLattice E (Fin δ)} (Y : U.Saturated) :
    WrittenSaturated θ U := by
  let read := periodReadTableau θ (Equiv.refl (Fin δ))
  have surj : Function.Surjective read := fun z => ⟨fun i => θ.equivFun (z i),
    funext fun i => θ.equivFun.symm_apply_apply (z i)⟩
  exact ⟨(Y.1.restrictScalars ℤ).comap read, Y, Submodule.map_comap_eq_of_surjective surj _⟩

omit [IsTotallyReal E] in
@[simp] theorem writtenSaturatedCoords_read {U : HermitianLattice E (Fin δ)} (Y : U.Saturated) :
    (writtenSaturatedCoords (θ := θ) Y).read = Y := by
  apply WrittenSaturated.read_eq
  exact Submodule.map_comap_eq_of_surjective
    (fun z => ⟨fun i => θ.equivFun (z i), funext fun i => θ.equivFun.symm_apply_apply (z i)⟩) _

/-- Lower bound for the covolume from the least eigenvalue of the
ambient integer grid. -/
theorem periodRelativeGroup_covol_lower_of_table {F : Type} [Field F] [NumberField F]
    [IsTotallyReal F] {θ : Basis (Fin n) ℚ F} {T : Fin n → Fin n → Fin n → ℚ}
    (hT : IsMultiplicationTable θ T)
    (x : WrittenLattice n δ) (U : HermitianLattice F (Fin δ)) (hx : IsEncodingOf θ x U)
    (Y : WrittenSaturated θ U) (a : ℕ) :
    let Q := periodCoordinateGram T x.2 (periodCarrierDenominator x)
    (∀ z : Fin (δ*n) → ℝ, (2 ^ a)⁻¹ * (z ⬝ᵥ z) ≤ z ⬝ᵥ Q.map (↑) *ᵥ z) →
    ((2 : ℝ) ^ a)⁻¹ ^ (moduleRank Y.read.1 * n) ≤ U.metric.covol Y.read.1 ^ 2 := by
  intro Q eigen
  let q := periodCarrierDenominator x
  let R := periodRelativeGroup q Y.1
  let read := periodReadTableau θ (Equiv.refl (Fin δ))
  have readInj : Function.Injective read := fun u v e => funext fun j =>
    θ.equivFun.symm.injective (congrFun e j)
  have map := periodRelativeGroup_map (writtenSaturated_le_writtenCarrier x hx Y)
  have rk : finrank ℤ R = moduleRank Y.read.1*n := by
    have nq : finrank ℚ F = n := by simpa using finrank_eq_card_basis θ
    rw [(Submodule.equivMapOfInjective _ (periodIntegerEmbedding_injective (periodCarrierDenominator_pos x)) R).finrank_eq,
      map, (Submodule.equivMapOfInjective _ readInj Y.1).finrank_eq, Y.map_read]
    exact finrank_int_eq_moduleRank_mul.trans (congrArg (moduleRank Y.read.1 * ·) nq)
  have hQ : Q.PosDef := periodCoordinateGram_posDef_of_table hT x U hx (periodCarrierDenominator_pos x)
  have h := isGram_vecsOf hQ
  have h₀ := isGram_vecsOf (PosDef.one : (1 : Matrix (Fin (δ*n)) (Fin (δ*n)) ℚ).PosDef)
  rw [← rk, ← periodRelativeGroup_gram_det_of_table hT x U hx Y, ← h.covol_sq]
  exact (le_mul_of_one_le_right (by positivity) (one_le_covol_sq h₀ R)).trans
    (pow_mul_covol_sq_le h h₀ R (by positivity) eigen)

/-- Lower bound for the covolume from the least eigenvalue of the
ambient integer grid. -/
theorem periodRelativeGroup_covol_lower (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ E θ A)
    (size : ∀ i, (A i).card = finrank E K)
    (x : WrittenLattice n δ) (U : HermitianLattice E (Fin δ)) (hx : IsEncodingOf θ x U)
    (Y : WrittenSaturated θ U) (a : ℕ) :
    let T := periodMultiplicationTable p (fun j => (A j).image ZMod.val)
    let Q := periodCoordinateGram T x.2 (periodCarrierDenominator x)
    (∀ z : Fin (δ*n) → ℝ, (2 ^ a)⁻¹ * (z ⬝ᵥ z) ≤ z ⬝ᵥ Q.map (↑) *ᵥ z) →
    ((2 : ℝ) ^ a)⁻¹ ^ (moduleRank Y.read.1 * n) ≤ U.metric.covol Y.read.1 ^ 2 :=
  periodRelativeGroup_covol_lower_of_table (periodMultiplicationTable_eq hz pres size) x U hx Y a

/-- A bound for all degree heights from a lower bound on the integral
grid metric and an upper bound on the discriminant. -/
theorem periodDegree_le_of_covol_lower (U : HermitianLattice E (Fin δ))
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

end PrimeFiltration.OneField
