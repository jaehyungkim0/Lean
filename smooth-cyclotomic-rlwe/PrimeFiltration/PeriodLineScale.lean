import PrimeFiltration.PeriodLineGeometry

namespace PrimeFiltration.RankOne
open QL QL.P01 Module NumberField Matrix

variable {p n : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ F} {A : Fin n → Finset (ZMod p)} [IsTotallyReal F]

/-- The LLL seed incurs a logarithmic additive loss. This weaker bound
than the exact LLL constant will still be absorbed by a tensor power. -/
theorem periodLineScale_le (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ F θ A)
    (size : ∀ i, (A i).card = finrank F K) (h : Fin n → ℚ) (C : Matrix (Fin n) (Fin n) ℚ)
    (U : HermitianLattice F (Fin 1))
    (carrier : ∀ y, y ∈ U.carrierModule ↔ ∀ i,
      y i ∈ Submodule.span ℤ (Set.range fun j => θ.equivFun.symm (C j)))
    (metric : U.metric.Over (formMatrix (θ.equivFun.symm h))) (rank : U.rank = 1)
    (q : ℚ) (hq : 0 < q)
    (short : q^n ≤ (2 : ℚ)^(n*n) /
      (periodLineGram (periodMultiplicationTable p (fun i => (A i).image ZMod.val)) h C).det) :
    Real.log ((p : ℝ)^2 * (q : ℝ)) ≤ 2*U.deg + (n : ℝ) * Real.log 2 + 2*Real.log p := by
  let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
  let G := periodLineGram T h C
  let d := U.deg
  let vol := U.metric.covol U.carrierModule
  have dim : finrank ℚ F = n := by simpa using Module.finrank_eq_card_basis θ
  have npos : 0 < n := dim ▸ Module.finrank_pos
  have nr : (0 : ℝ) < n := by exact_mod_cast npos
  have br : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have qr : (0 : ℝ) < q := by exact_mod_cast hq
  have gn : (0 : ℝ) < G.det := by exact_mod_cast (periodLineGram_pos hz pres size h C U carrier metric rank).det_pos
  have law : vol = intCovol F * Real.exp (-((n : ℝ)*d)) := by
    dsimp only [vol, d]
    rw [Metric.covol_eq _ U.finitelyGenerated, show moduleRank U.carrierModule = 1 from rank,
      dim, pow_one]
  have discr : (1 : ℝ) ≤ |(NumberField.discr F : ℝ)| := by
    exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero F)
  have detForm : (G.det : ℝ) =
      |(NumberField.discr F : ℝ)| * Real.exp (-((n : ℝ)*d))^2 := by
    have eq := periodLineGram_covol hz pres size h C U carrier metric rank
    change (G.det : ℝ) = (n : ℝ)^n * vol^2 at eq
    rw [eq, law, mul_pow, intCovol, Real.sq_sqrt (by positivity), dim]
    field_simp
  have detLower : Real.exp (-((n : ℝ)*d))^2 ≤ (G.det : ℝ) := by
    rw [detForm]
    exact le_mul_of_one_le_left (by positivity) discr
  have prodBound : (q : ℝ)^n * (G.det : ℝ) ≤ (2 : ℝ)^(n*n) := by
    apply (le_div_iff₀ gn).mp
    exact_mod_cast short
  have logBound := Real.log_le_log (mul_pos (pow_pos qr _) gn) prodBound
  rw [Real.log_mul (pow_ne_zero _ qr.ne') gn.ne', Real.log_pow, Real.log_pow] at logBound
  have logDet := Real.log_le_log (pow_pos (Real.exp_pos _) _) detLower
  rw [Real.log_pow, Real.log_exp] at logDet
  have logq : Real.log (q : ℝ) ≤ 2*d + (n : ℝ) * Real.log 2 := by
    apply le_of_mul_le_mul_left (a := (n : ℝ)) _ nr
    push_cast at logBound logDet
    nlinarith only [logDet, logBound]
  rw [Real.log_mul (pow_ne_zero _ br.ne') qr.ne', Real.log_pow]
  change _ ≤ 2*d + (n : ℝ) * Real.log 2 + 2*Real.log p
  push_cast
  linarith

end PrimeFiltration.RankOne
