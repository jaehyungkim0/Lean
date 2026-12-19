import PrimeFiltration.PeriodRankOneChain
import PrimeFiltration.PeriodDeterminantUniformSeed
import QL.Lattice.Hermitian.OperatorNorm

namespace PrimeFiltration.RankOne
open QL QL.P01 OneField Module NumberField Matrix
open scoped ENNReal

/-- The complete determinant-line descent in the sampling-oracle
model. It computes the high seed and uses bounded batches of scalar trials. -/
noncomputable def writtenUniformDeterminantDescent {n d : ℕ} (p : ℕ)
    (T : Fin (n+1) → Fin (n+1) → Fin (n+1) → ℚ)
    (D : Matrix (Fin (n+1)) (Fin (n+1)) ℚ) (x : WrittenLattice (n+1) d) :
    Alg SamplingAndCoins (Option ((Fin (n+1) → ℚ) × ℚ)) :=
  let J := periodSeedDepth p (n+1)
  let y := writtenDeterminantUniform T x
  let seed := writtenUniformDeterminantSeed p T x (2^J)
  periodRankOneChain p T D y J seed

private theorem periodRootScale_bounds (p n : ℕ) (hp : 0 < p) (hn : 0 < n)
    (s : ℚ) (hs : 0 < s) :
    let B := 320*(p : ℝ)*n*√(periodRootLog n : ℝ)
    1 ≤ B ∧ (∀ j, 0 < periodRootScale p n s j) ∧
      ∀ j, ((periodRootScale p n s (j+1) : ℚ) : ℝ) ≤ B * √(periodRootScale p n s j : ℝ) := by
  let B := 320*(p : ℝ)*n*√(periodRootLog n : ℝ)
  have pp : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have np : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have lp : (1 : ℝ) ≤ periodRootLog n := by
    have low : 1 ≤ periodRootLog n := Nat.succ_le_succ (Nat.zero_le _)
    exact_mod_cast low
  have rp := Real.one_le_sqrt.2 lp
  have base : (1 : ℝ) ≤ 320 := by norm_num
  have B1 := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le base pp) np) rp
  have positive (j : ℕ) : 0 < periodRootScale p n s j := by
    induction j with
    | zero => exact hs
    | succ j ih =>
      exact mul_pos (by norm_num) (periodRootTolerance_spec p n hp hn ih).1
  exact ⟨B1, positive, fun j => (periodRootTolerance_spec p n hp hn (positive j)).2.2⟩

variable {p n d : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin (n+1)) ℚ F} {A : Fin (n+1) → Finset (ZMod p)} [IsTotallyReal F]

set_option maxHeartbeats 1600000 in
/-- The local determinant-line problem is solved on the
intrinsic reindexed Weyl lattice, with controlled logarithmic majorization
and explicit failure probability in the Gaussian-oracle model. -/
theorem writtenUniformDeterminantDescent_spec (hz : IsPrimitiveRoot ζ p)
    (pres : IsPeriodPresentation ζ F θ A) (size : ∀ i, (A i).card = finrank F K)
    (realField : ∀ w : F →+* ℂ, ∃ v : F →+* ℝ, w = Complex.ofRealHom.comp v)
    (v₀ : Place F) (x : WrittenLattice (n+1) d) (U : LatData F (Fin d))
    (hx : IsEncodingOf θ x U.lat) (hd : 0 < d) (answers : AllowedAnswers SamplingAndCoins) :
    let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
    let D : Matrix (Fin (n+1)) (Fin (n+1)) ℚ := .of (periodSharpRows p (n+1) (writeCells A))
    let alg := writtenUniformDeterminantDescent p T D x
    let W := (U.weyl (1 • Shape.ω d d)).lat.reindex (uniformDeterminantCoordinate d 1)
    alg.Abides answers (OnInstance (n+1)) (fun opt => ∀ a, opt = some a →
      let φ := formMatrix (θ.equivFun.symm a.1)
      W.IsIntegralForm φ ∧ 0 < a.2 ∧
        (∀ v : Place F, W.IsAtMostAt v (φ.map v) ((a.2 : ℝ) • W.metric.gram v)) ∧
        Real.log (a.2 : ℝ) ≤ 2*U.lat.deg + 1 +
          2*Real.log (320*(p : ℝ)*(n+1 : ℕ)*√(periodRootLog (n+1) : ℝ))) ∧
      alg.prob gauss (· = none) ≤ 1/2 := by
  let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
  let D : Matrix (Fin (n+1)) (Fin (n+1)) ℚ := .of (periodSharpRows p (n+1) (writeCells A))
  let y := writtenDeterminantUniform T x
  let I := ∏ i, U.ideal i
  let H := θ.equivFun.symm (y.2 0 0)
  let J := periodSeedDepth p (n+1)
  let seed := writtenUniformDeterminantSeed p T x (2^J)
  let W (k : ℕ) := (U.weyl (k • Shape.ω d d)).lat.reindex (uniformDeterminantCoordinate d k)
  obtain ⟨basis, _⟩ := writtenDeterminantUniform_spec hz pres size x U hx hd v₀
  obtain ⟨pos, first⟩ := writtenDeterminantUniform_weyl hz pres size x U hx hd v₀ 1
  obtain ⟨_, high⟩ := writtenDeterminantUniform_weyl hz pres size x U hx hd v₀ (2^J)
  have ne : I ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => U.ne i
  change W (2^J) = powerLine I H pos (2^J) at high
  change W 1 = powerLine I H pos 1 at first
  obtain ⟨seedIntegral, seedPos, seedMajor, seedLog⟩ :=
    writtenUniformDeterminantSeed_spec hz pres size v₀ x U hx hd (2^J)
  change 0 < seed.2 at seedPos
  have initial : PeriodPowerMajorized θ I H pos (2^J) seed := by
    refine ⟨high ▸ seedIntegral, seedPos, ?_⟩
    intro v
    have point := seedMajor v
    change (W (2^J)).IsAtMostAt v ((formMatrix (θ.equivFun.symm seed.1)).map v)
      ((seed.2 : ℝ) • (W (2^J)).metric.gram v) at point
    rw [high] at point
    let M := powerLine I H pos (2^J)
    have : M.Full := HermitianLattice.full_ofIdeals (fun _ => pow_ne_zero _ ne) _
    have member : (fun _ : Fin 1 => (1 : ℝ)) ∈ M.spaceAt v := by
      rw [HermitianLattice.spaceAt_eq, HermitianLattice.fiber_eq_top]
      trivial
    have test := point _ member
    simpa [formMatrix, dotProduct, mulVec, M, powerLine, HermitianLattice.ofIdeals, Metric.ofE, Metric.ofReal,
      smul_eq_mul] using test
  obtain ⟨solved, fail⟩ := periodRankOneChain_spec hz pres size realField y I ne basis pos J seed initial answers
  have pp := (Fact.out : p.Prime).pos
  have depth := (periodSeedDepth_spec p (n+1) pp).1
  obtain ⟨B1, positive, recurrence⟩ := periodRootScale_bounds p (n+1) pp (Nat.succ_pos _) seed.2 seedPos
  have logScale := periodRankOneDescent_bound p (n+1) J pp U.lat.deg
    (320*(p : ℝ)*(n+1 : ℕ)*√(periodRootLog (n+1) : ℝ)) B1
    (fun j => (periodRootScale p (n+1) seed.2 j : ℝ))
    (fun j _ => Rat.cast_pos.2 (positive j)) depth (by simpa only [periodRootScale, Nat.cast_pow, Nat.cast_ofNat, mul_assoc] using seedLog) (fun j _ => recurrence j)
  refine ⟨⟨?_,solved.asks⟩,fail⟩
  intro opt out a accepted
  obtain ⟨⟨integral,positive,major⟩,scale⟩ := solved.sure opt out a accepted
  refine ⟨?_, positive, ?_, ?_⟩
  · change (W 1).IsIntegralForm _
    rw [first]
    exact integral
  · intro v
    change (W 1).IsAtMostAt v ((formMatrix (θ.equivFun.symm a.1)).map v)
      ((a.2 : ℝ) • (W 1).metric.gram v)
    rw [first]
    intro t _
    have bound := mul_le_mul_of_nonneg_left (major v) (sq_nonneg (t 0))
    simpa [formMatrix, dotProduct, mulVec, powerLine, HermitianLattice.ofIdeals, Metric.ofE, Metric.ofReal,
      smul_eq_mul, H, pow_one, pow_two, ← mul_assoc, mul_left_comm, mul_comm] using bound
  · rw [scale]
    exact logScale

end PrimeFiltration.RankOne
