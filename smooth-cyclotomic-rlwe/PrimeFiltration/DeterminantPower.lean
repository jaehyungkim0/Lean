import PrimeFiltration.RankOnePowers
import Mathlib.Analysis.Complex.ExponentialBounds

namespace PrimeFiltration.RankOne
open QL QL.P01 NumberField Matrix Module

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin 2) ℚ F} {A : Fin 2 → Finset (ZMod p)} [IsTotallyReal F]

section General
variable {E : Type} [Field E] [NumberField E]

omit [NumberField E] in
private theorem power_pos {H : E} (pos : ∀ v : Place E, 0 < v H) (k : ℕ) :
    TotPos (formMatrix (H^k)) := by
  intro v
  have d : (formMatrix (H^k)).map v = Matrix.diagonal (fun _ : Fin 1 => (v H)^k) := by
    ext i j; fin_cases i; fin_cases j; simp [formMatrix]
  rw [d, posDef_diagonal_iff]
  exact fun _ => pow_pos (pos v) _

/-- The line with ideal I^k and the kth tensor power of the metric. -/
noncomputable def powerLine (I : FractionalIdealOf E) (H : E) (pos : ∀ v : Place E, 0 < v H)
    (k : ℕ) : HermitianLattice E (Fin 1) :=
  HermitianLattice.ofIdeals (fun _ => I^k) (Metric.ofE (formMatrix (H^k)) (power_pos pos k))

theorem power_rank (I : FractionalIdealOf E) (hne : I ≠ 0) (H : E)
    (pos : ∀ v : Place E, 0 < v H) (k : ℕ) : (powerLine I H pos k).rank = 1 := by
  let _ : (powerLine I H pos k).Full :=
    HermitianLattice.full_ofIdeals (fun _ => pow_ne_zero k hne) _
  exact (powerLine I H pos k).rk_eq_card.trans (Fintype.card_fin 1)

end General

omit [IsTotallyReal F] in
theorem power_presents (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ F θ A)
    (C : MatQ) (I : FractionalIdealOf F)
    (basis : Submodule.span ℤ (Set.range fun j => θ.equivFun.symm (C j)) =
      (I : Submodule (RingOfIntegers F) F).restrictScalars ℤ)
    (h : PairQ) (pos : ∀ v : Place F, 0 < v (θ.equivFun.symm h)) (k : ℕ) :
    Presents θ (writePower p C h k) (powerLine I (θ.equivFun.symm h) pos k) := by
  constructor
  · intro y
    rw [show (powerLine I (θ.equivFun.symm h) pos k).carrierModule =
      directSumOfIdeals (fun _ : Fin 1 => I^k) from rfl, mem_directSumOfIdeals]
    apply forall_congr'
    intro i
    have e : idealVector θ (writePower p C h k) i = fun j => θ.equivFun.symm (powerRows p C k j) := by
      funext j
      apply congrArg θ.equivFun.symm
      exact congrFun (rows_pack (powerRows p C k) (powCoeff p h k)) j
    rw [e, power_span hz pres C I basis k]
    rfl
  · intro v
    ext i j
    change v ((θ.equivFun.symm h)^k) = v (θ.equivFun.symm (powCoeff p h k))
    rw [decode_pow hz pres]

/-- Comparison with the project's adapted cφ = 2 log A(2,2) + 12. -/
theorem adapted_constant (p : ℕ) (hp : 0 < p) (C : ℝ) (hC : 1 ≤ C) :
    2*Real.log p + Real.log 2 ≤ 2*Real.log (C*(p:ℝ)*2*Real.sqrt (Real.log 8)) + 12 := by
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  have log8 : 1 ≤ Real.log 8 := (Real.le_log_iff_exp_le (by norm_num)).2 (by linarith [Real.exp_one_lt_three])
  have sq : 1 ≤ Real.sqrt (Real.log 8) := (Real.one_le_sqrt).2 log8
  have cp : (p:ℝ) ≤ C * p := by simpa using mul_le_mul_of_nonneg_right hC hp'.le
  have pp : (p:ℝ) ≤ C*p*2*Real.sqrt (Real.log 8) := by
    calc (p:ℝ) ≤ C*p*2 := by linarith
         _ ≤ _ := by simpa using mul_le_mul_of_nonneg_left sq (by positivity : 0 ≤ C * (p:ℝ) * 2)
  linarith [Real.log_le_log hp' pp, Real.log_two_lt_d9]

/-- The initializer needs only one determinant ideal and its scalar metric as input.
The fractional ideal power, the tensor metric and the degree in the conclusion
are the intrinsic ones, for every k including 0. -/
theorem initializePower_spec (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ F θ A)
    (C : MatQ) (I : FractionalIdealOf F) (hne : I ≠ 0)
    (basis : Submodule.span ℤ (Set.range fun j => θ.equivFun.symm (C j)) =
      (I : Submodule (RingOfIntegers F) F).restrictScalars ℤ)
    (h : PairQ) (pos : ∀ v : Place F, 0 < v (θ.equivFun.symm h)) (k : ℕ) :
    let U := powerLine I (θ.equivFun.symm h) pos k
    let ans := initializePower p C h k
    let φ := formMatrix (θ.equivFun.symm ans.1)
    U.IsIntegralForm φ ∧ 0 < ans.2 ∧
    (∀ v : Place F, U.IsAtMostAt v (φ.map v) ((ans.2:ℝ) • U.metric.gram v)) ∧
    Real.log (ans.2:ℝ) ≤ 2*U.deg + 2*Real.log p + Real.log 2 :=
  initialize_spec hz pres _ _ (power_presents hz pres C I basis h pos k) (power_rank I hne _ pos k)

end PrimeFiltration.RankOne
