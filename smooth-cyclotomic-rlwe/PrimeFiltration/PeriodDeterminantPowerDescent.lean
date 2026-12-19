import PrimeFiltration.PeriodDeterminantUniformDescent
import PrimeFiltration.PeriodRankOneMajorized

namespace PrimeFiltration.RankOne

open QL QL.P01 OneField Matrix Module NumberField Real
open scoped ENNReal

/-- Run the scalar descent on the requested determinant power. Its loss is
paid once on this line, regardless of the power. -/
noncomputable def writtenDeterminantPowerDescent {n d : ℕ} (p : ℕ)
    (T : Fin (n+1) → Fin (n+1) → Fin (n+1) → ℚ)
    (D : Matrix (Fin (n+1)) (Fin (n+1)) ℚ) (x : WrittenLattice (n+1) d) (k : ℕ) :
    Alg SamplingAndCoins (Option ((Fin (n+1) → ℚ) × ℚ)) :=
  let J := periodSeedDepth p (n+1)
  let y := writtenUniformPoweredDeterminant T x k
  let seed := writtenUniformDeterminantSeed p T x (k * 2^J)
  periodRankOneChain p T D y J seed

variable {p n d : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin (n+1)) ℚ F} {A : Fin (n+1) → Finset (ZMod p)} [IsTotallyReal F]

set_option maxHeartbeats 1950000 in
theorem writtenDeterminantPowerDescent_spec (hz : IsPrimitiveRoot ζ p)
    (pres : IsPeriodPresentation ζ F θ A) (size : ∀ i, (A i).card = finrank F K)
    (realField : ∀ w : F →+* ℂ, ∃ v : F →+* ℝ, w = Complex.ofRealHom.comp v)
    (v₀ : Place F) (x : WrittenLattice (n+1) d) (U : LatData F (Fin d))
    (hx : IsEncodingOf θ x U.lat) (hd : 0 < d) (k : ℕ) (answers : AllowedAnswers SamplingAndCoins) :
    let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
    let D : Matrix (Fin (n+1)) (Fin (n+1)) ℚ := .of (periodSharpRows p (n+1) (writeCells A))
    let alg := writtenDeterminantPowerDescent p T D x k
    let h := (writtenDeterminantUniform T x).2 0 0
    let W := (U.weyl (k • Shape.ω d d)).lat.reindex (uniformDeterminantCoordinate d k)
    alg.Abides answers (OnInstance (n+1)) (fun opt => ∀ a, opt = some a →
      ∃ pos : ∀ v : Place F, 0 < v (θ.equivFun.symm h),
        W = powerLine (∏ j, U.ideal j) (θ.equivFun.symm h) pos k ∧
        PeriodPowerMajorized θ (∏ j, U.ideal j) (θ.equivFun.symm h) pos k a ∧
        log (a.2 : ℝ) ≤ 2*(k*U.lat.deg) + 1 +
          2*log (320*(p : ℝ)*(n+1 : ℕ)*√(periodRootLog (n+1) : ℝ))) ∧
      alg.prob gauss (· = none) ≤ 1/2 := by
  let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
  let D : Matrix (Fin (n+1)) (Fin (n+1)) ℚ := .of (periodSharpRows p (n+1) (writeCells A))
  let y₀ := writtenDeterminantUniform T x
  let y := writtenUniformPoweredDeterminant T x k
  let H := θ.equivFun.symm (y₀.2 0 0)
  let Hk := θ.equivFun.symm (y.2 0 0)
  let I := ∏ j, U.ideal j
  let W (m : ℕ) := (U.weyl (m • Shape.ω d d)).lat.reindex (uniformDeterminantCoordinate d m)
  let J := periodSeedDepth p (n+1)
  let seed := writtenUniformDeterminantSeed p T x (k * 2^J)
  obtain ⟨basis, _⟩ := writtenDeterminantUniform_spec hz pres size x U hx hd v₀
  obtain ⟨rows, value⟩ := periodWriteLinePower_spec hz pres size y₀ I basis k
  change Hk = H^k at value
  obtain ⟨pos, line⟩ := writtenDeterminantUniform_weyl hz pres size x U hx hd v₀ k
  obtain ⟨_, high⟩ := writtenDeterminantUniform_weyl hz pres size x U hx hd v₀ (k*2^J)
  have hIk : I^k ≠ 0 := pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun j _ => U.ne j)
  have posk (v : Place F) : 0 < v Hk := by rw [value,map_pow]; exact pow_pos (pos v) _
  have same (m : ℕ) : powerLine (I^k) Hk posk m = powerLine I H pos (k*m) := by
    unfold powerLine
    simp only [value, pow_mul]
  obtain ⟨hInt, hPos, hMajor, hLog⟩ :=
    writtenUniformDeterminantSeed_spec hz pres size v₀ x U hx hd (k*2^J)
  change W (k*2^J) = powerLine I H pos (k*2^J) at high
  have identify : W (k*2^J) = powerLine (I^k) Hk posk (2^J) :=
    high.trans (same _).symm
  have initial : PeriodPowerMajorized θ (I^k) Hk posk (2^J) seed := by
    refine ⟨identify ▸ hInt, hPos, ?_⟩
    intro v
    have cap := hMajor v
    change (W (k*2^J)).IsAtMostAt v ((formMatrix (θ.equivFun.symm seed.1)).map v)
      ((seed.2 : ℝ) • (W (k*2^J)).metric.gram v) at cap
    rw [identify] at cap
    let M := powerLine (I^k) Hk posk (2^J)
    have : M.Full := HermitianLattice.full_ofIdeals (fun _ => pow_ne_zero _ hIk) _
    have member : (fun _ : Fin 1 => (1 : ℝ)) ∈ M.spaceAt v := by
      rw [HermitianLattice.spaceAt_eq, HermitianLattice.fiber_eq_top]
      trivial
    simpa [formMatrix, dotProduct, mulVec, M, powerLine, HermitianLattice.ofIdeals, Metric.ofE, Metric.ofReal,
      smul_eq_mul] using cap _ member
  obtain ⟨solved, fail⟩ := periodRankOneChain_spec hz pres size realField y (I^k) hIk rows posk J seed initial answers
  have pp := (Fact.out : p.Prime).pos
  let B := 320*(p : ℝ)*(n+1 : ℕ)*√(periodRootLog (n+1) : ℝ)
  have B1 : 1 ≤ B := by
    have p1 : (1 : ℝ) ≤ p := by exact_mod_cast pp
    have n1 : (1 : ℝ) ≤ (n+1 : ℕ) := by exact_mod_cast Nat.succ_pos n
    have r1 : (1 : ℝ) ≤ periodRootLog (n+1) := by exact_mod_cast Nat.succ_pos (20*(n+1)).log2
    change 1 ≤ 320 * (p : ℝ) * ↑(n+1) * _
    calc (1 : ℝ) ≤ 320 * 1 * 1 * 1 := by norm_num
      _ ≤ _ := by gcongr; exact Real.one_le_sqrt.2 r1
  have positive (j : ℕ) : 0 < periodRootScale p (n+1) seed.2 j := by
    induction j with
    | zero => exact hPos
    | succ j ih => exact mul_pos (by norm_num) (periodRootTolerance_spec p _ pp (Nat.succ_pos _) ih).1
  have seedLog : log (seed.2 : ℝ) ≤ 2*(2:ℝ)^J*(k*U.lat.deg) + (n+1 : ℕ)*log 2 + 2*log p := by
    change log (seed.2 : ℝ) ≤ _ at hLog
    push_cast at hLog ⊢
    linarith only [hLog]
  have logScale := periodRankOneDescent_bound p (n+1) J pp (k*U.lat.deg) B B1
    (fun j => (periodRootScale p (n+1) seed.2 j : ℝ)) (fun j _ => Rat.cast_pos.2 (positive j))
    (periodSeedDepth_spec p (n+1) pp).1 seedLog
    (fun j _ => (periodRootTolerance_spec p _ pp (Nat.succ_pos _) (positive j)).2.2)
  refine ⟨⟨?_, solved.asks⟩, fail⟩
  intro o out a ha
  obtain ⟨⟨integral, apos, major⟩, scale⟩ := solved.sure o out a ha
  refine ⟨pos, line, ⟨?_, apos, ?_⟩, ?_⟩
  · have eq : powerLine (I^k) Hk posk 1 = powerLine I H pos k := by simpa only [mul_one] using same 1
    exact eq ▸ integral
  · intro v
    have bound := major v
    change v (θ.equivFun.symm a.1) ≤ (a.2 : ℝ) * (v Hk)^1 at bound
    change v (θ.equivFun.symm a.1) ≤ (a.2 : ℝ) * (v H)^k
    simpa only [value,map_pow,pow_one] using bound
  · rw [scale]
    exact logScale

end PrimeFiltration.RankOne
