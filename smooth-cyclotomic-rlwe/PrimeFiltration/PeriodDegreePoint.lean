import PrimeFiltration.PeriodSaturatedGram
import QL.Lattice.Hermitian.Degree.Covolume

namespace PrimeFiltration.OneField

open QL QL.P01 Matrix Module NumberField

/-- Encode a degree point by its rank and the positive rational
`exp(-2*n*degree)`. -/
noncomputable def writtenDegreePoint {n δ : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (H : WrittenCovariance (n := n) (r := δ)) (Y : Submodule ℤ (Fin δ → Fin n → ℚ)) : ℕ × ℚ :=
  let r := finrank ℤ Y / n
  (r, (writtenSaturatedGram T H Y).det / (|writtenPeriodDiscriminant T| / (n : ℚ)^n)^r)

variable {p n δ : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ F} {A : Fin n → Finset (ZMod p)}

set_option maxHeartbeats 2200000 in
theorem writtenDegreePoint_spec_of_table {n δ : ℕ} {L : Type} [Field L] [NumberField L] [IsTotallyReal L]
    {β : Basis (Fin n) ℚ L} {T : Fin n → Fin n → Fin n → ℚ}
    (hT : IsMultiplicationTable β T) (hD : writtenPeriodDiscriminant T = (NumberField.discr L : ℚ))
    (x : WrittenLattice n δ) (U : HermitianLattice L (Fin δ)) (hx : IsEncodingOf β x U)
    (Y : WrittenSaturated β U) :
    let out := writtenDegreePoint T x.2 Y.1
    out.1 = moduleRank Y.read.1 ∧
      (out.2 : ℝ) = Real.exp (-(2 * n * U.metric.degree Y.read.1)) := by
  intro out
  let degree := U.metric.degree Y.read.1
  let covol := U.metric.covol Y.read.1
  let r := moduleRank Y.read.1
  let disc := NumberField.discr L
  have nEq : finrank ℚ L = n := by simpa using finrank_eq_card_basis β
  have hfg : Y.read.1.FG := U.fg_of_le Y.read.2.le
  have rEq : finrank ℤ Y.1 / n = r := Y.rank_eq
  have cov : covol = intCovol L ^ r * Real.exp (-(n * degree)) := by
    have h := U.metric.covol_eq hfg
    have hn : (finrank ℚ L : ℝ) = n := congrArg (Nat.cast : ℕ → ℝ) nEq
    simpa only [covol, r, degree, hn] using h
  have iv : (intCovol L)^2 = |(disc : ℝ)| / (n : ℝ)^n := by
    unfold intCovol
    rw [Real.sq_sqrt (by positivity)]
    simp only [disc,nEq]
  have sq : covol^2 = (intCovol L ^ 2)^r * Real.exp (-(2*n*degree)) := by
    rw [cov, mul_pow, ← pow_mul, ← pow_mul, mul_comm r 2, ← Real.exp_nat_mul]
    congr 2
    norm_num
    ring
  have numerator : 0 < (intCovol L ^ 2)^r := by positivity
  refine ⟨rEq, ?_⟩
  change (((writtenSaturatedGram T x.2 Y.1).det /
      (|writtenPeriodDiscriminant T| / (n : ℚ)^n)^(finrank ℤ Y.1 / n) : ℚ) : ℝ) =
        Real.exp (-(2 * n * degree))
  rw [rEq, hD]
  push_cast only [Rat.cast_div, Rat.cast_abs, Rat.cast_natCast, Rat.cast_pow, Rat.cast_intCast]
  rw [writtenSaturatedGram_det_eq_of_table hT x U hx Y, ← iv, sq]
  exact mul_div_cancel_left₀ _ numerator.ne'

theorem writtenDegreePoint_spec [IsTotallyReal F] (hz : IsPrimitiveRoot ζ p)
    (pres : IsPeriodPresentation ζ F θ A) (size : ∀ i, (A i).card = finrank F K)
    (x : WrittenLattice n δ) (U : HermitianLattice F (Fin δ)) (hx : IsEncodingOf θ x U)
    (Y : WrittenSaturated θ U) :
    let T := periodMultiplicationTable p (fun a => (A a).image ZMod.val)
    let out := writtenDegreePoint T x.2 Y.1
    out.1 = moduleRank Y.read.1 ∧
      (out.2 : ℝ) = Real.exp (-(2 * n * U.metric.degree Y.read.1)) :=
  writtenDegreePoint_spec_of_table (periodMultiplicationTable_eq hz pres size)
    (writtenPeriodDiscriminant_eq hz pres size) x U hx Y

end PrimeFiltration.OneField
