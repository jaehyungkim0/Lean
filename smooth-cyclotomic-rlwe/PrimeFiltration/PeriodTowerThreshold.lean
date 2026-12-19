import PrimeFiltration.PeriodTowerStep
import PrimeFiltration.PeriodRelativeCovolume
import PrimeFiltration.PeriodImprovementCovolume
import QL.Num.Logs.Basic

namespace PrimeFiltration.OneField

open QL Module NumberField

theorem periodIntegerCovol_log_lower (E : Type) [Field E] [NumberField E] :
    -(1 / 2 : ℝ) * Real.log (finrank ℚ E) ≤ Real.log (intCovol E) / finrank ℚ E := by
  let n := finrank ℚ E
  have npos : (0 : ℝ) < n := Nat.cast_pos.2 finrank_pos
  have disc : 1 ≤ |(NumberField.discr E : ℝ)| := by
    exact_mod_cast (Int.one_le_abs (NumberField.discr_ne_zero E))
  have ic : 0 < intCovol E := intCovol_pos
  have eq : (intCovol E)^2 = |(NumberField.discr E : ℝ)| / (n : ℝ)^n := by
    unfold intCovol
    rw [Real.sq_sqrt (by positivity)]
  have log := Real.log_nonneg disc
  have e := congrArg Real.log eq
  rw [Real.log_pow, Real.log_div (by positivity) (pow_ne_zero _ npos.ne'), Real.log_pow] at e
  change -(1/2 : ℝ) * Real.log n ≤ Real.log (intCovol E) / (n : ℝ)
  rw [le_div_iff₀ npos]
  norm_num at e ⊢
  have nonneg : 0 ≤ Real.log (NumberField.discr E : ℝ) := by
    simpa only [Real.log_abs] using log
  nlinarith only [e,nonneg]

private theorem periodIntegerCovol_log_upper {p n : ℕ} [Fact p.Prime] {K : Type}
    [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K] {ζ : K}
    {E : IntermediateField ℚ K} [IsTotallyReal E] {θ : Basis (Fin n) ℚ E}
    {A : Fin n → Finset (ZMod p)} (hz : IsPrimitiveRoot ζ p)
    (pres : IsPeriodPresentation ζ E θ A) (size : ∀ i, (A i).card = finrank E K) :
    Real.log (intCovol E) / finrank ℚ E ≤ (1/2 : ℝ) * Real.log p := by
  have npos : (0 : ℝ) < finrank ℚ E := Nat.cast_pos.2 finrank_pos
  have p0 : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have le := Real.log_le_log intCovol_pos (periodIntegerCovol_le hz pres size)
  rw [Real.log_pow, Real.log_sqrt p0.le] at le
  rw [div_le_iff₀ npos]
  nlinarith only [le]

/-- The relative shift in slopes is at most the logarithm of the
conductor. This uses the lower discriminant bound 1. -/
theorem periodRelativeCovolShift_le_log {p n : ℕ} [Fact p.Prime] {K : Type}
    [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K] {ζ : K}
    {F L : IntermediateField ℚ K} [IsTotallyReal F] [IsTotallyReal L]
    {θ : Basis (Fin n) ℚ F} {A : Fin n → Finset (ZMod p)} (hz : IsPrimitiveRoot ζ p)
    (pres : IsPeriodPresentation ζ F θ A) (size : ∀ i, (A i).card = finrank F K) (hp : 2 < p) :
    periodRelativeCovolShift F L ≤ Real.log p := by
  have upper := periodIntegerCovol_log_upper hz pres size
  have lower := periodIntegerCovol_log_lower L
  have dim : finrank ℚ L ≤ p := by
    have e := periodRealDegree_dvd hp L
    exact (Nat.le_of_dvd (by omega) e).trans (by omega)
  have le : Real.log (finrank ℚ L) ≤ Real.log p :=
    Real.log_le_log (Nat.cast_pos.2 finrank_pos) (Nat.cast_le.2 dim)
  unfold periodRelativeCovolShift
  linarith only [upper,lower,le]

/-- Rational threshold test for the first child term. The degree point
stores exp(-2 n degree), and the input precision stores exp(2 cutoff). -/
theorem periodTowerFirstSlope_test {p n r : ℕ} {u x : ℚ} {degree : ℝ}
    (p0 : 0 < p) (n0 : 0 < n) (r0 : 0 < r) (x0 : 0 < x)
    (spec : (u : ℝ) = Real.exp (-(2*n*degree))) :
    u * (x * (2*(p : ℚ))^8)^(n*r) < 1 ↔
      Real.log (x : ℝ)/2 + 4*Real.log (2*(p : ℝ)) < degree/r := by
  have pPos : (0 : ℝ) < 2*(p : ℝ) := by positivity
  have xPos : (0 : ℝ) < x := by exact_mod_cast x0
  have rPos : (0 : ℝ) < r := Nat.cast_pos.2 r0
  have nPos : (0 : ℝ) < n := Nat.cast_pos.2 n0
  have base : 0 < (x : ℝ)*(2*(p : ℝ))^8 := mul_pos xPos (pow_pos pPos _)
  have cast : (u * (x * (2*(p : ℚ))^8)^(n*r) < (1 : ℚ)) ↔
      (u : ℝ) * ((x : ℝ)*(2*(p : ℝ))^8)^(n*r) < 1 := by exact_mod_cast Iff.rfl
  rw [cast,spec, ← Real.exp_log (pow_pos base (n*r)), ← Real.exp_add, ← Real.exp_zero,
    Real.exp_lt_exp, Real.log_pow, Real.log_mul xPos.ne' (pow_ne_zero _ pPos.ne'),
    Real.log_pow, Nat.cast_mul, lt_div_iff₀ rPos]
  norm_num only [Nat.cast_ofNat]
  constructor
  · intro h
    exact lt_of_mul_lt_mul_left (by nlinarith only [h]) nPos.le
  · intro h
    have hn := mul_lt_mul_of_pos_left h nPos
    nlinarith only [hn]

end PrimeFiltration.OneField
