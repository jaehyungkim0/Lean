import PrimeFiltration.PeriodRootPowerSpec

namespace PrimeFiltration.RankOne
open QL QL.P01 OneField Module NumberField Matrix
open scoped ENNReal

/-- The scale is determined by the starting scale and the stage number. -/
noncomputable def periodRootScale (p n : ℕ) (s : ℚ) : ℕ → ℚ
  | 0 => s
  | j+1 => 20 * periodRootTolerance p n (periodRootScale p n s j)

theorem periodRootScale_den_dvd (p n : ℕ) (s : ℚ) (j : ℕ) :
    (periodRootScale p n s j).den ∣ s.den := by
  induction j with
  | zero => exact dvd_refl _
  | succ j ih => exact (periodRootTolerance_den_dvd p n _).trans ih

/-- The bounded trace-coordinate square-root descent on one written line. -/
noncomputable def periodRankOneChain {n : ℕ} (p : ℕ) (T : Fin n → Fin n → Fin n → ℚ)
    (D : Matrix (Fin n) (Fin n) ℚ) (x : WrittenLattice n 1) (J : ℕ)
    (seed : (Fin n → ℚ) × ℚ) : Alg SamplingAndCoins (Option ((Fin n → ℚ) × ℚ)) :=
  Alg.forEach (List.range J) (some seed) fun j state =>
    state.elim (pure none) fun ans =>
      Alg.tries (J+1) (periodRootPowerAlg p T D x (2^(J-(j+1))) ans)

private theorem failureBudget (J : ℕ) : (J : ℝ≥0∞) * (1/2)^(J+1) ≤ 1/2 := by
  have h : (J : ℝ≥0∞) ≤ (2 : ℝ≥0∞)^J := by
    exact_mod_cast (Nat.lt_two_pow_self (n := J)).le
  calc
    _ ≤ (2 : ℝ≥0∞)^J * (1/2)^(J+1) := mul_le_mul_left h _
    _ = _ := by
      rw [pow_succ (1/2 : ℝ≥0∞), ← mul_assoc, one_div, ← ENNReal.inv_pow, ENNReal.mul_inv_cancel]
      · simp
      · positivity
      · exact ENNReal.pow_ne_top (by simp)

variable {p n : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ F} {A : Fin n → Finset (ZMod p)} [IsTotallyReal F]

set_option maxHeartbeats 1600000 in
/-- With a valid high-power seed, the bounded written chain returns a
majorizing integral form on the original line, or an explicit failure.
All queries are valid and the rejection probability is at most half. -/
theorem periodRankOneChain_spec (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ F θ A)
    (size : ∀ i, (A i).card = finrank F K)
    (realField : ∀ w : F →+* ℂ, ∃ v : F →+* ℝ, w = Complex.ofRealHom.comp v)
    (x : WrittenLattice n 1) (I : FractionalIdealOf F) (hne : I ≠ 0)
    (basis : Submodule.span ℤ (Set.range (idealVector θ x 0)) =
      (I : Submodule (𝓞 F) F).restrictScalars ℤ)
    (hH : ∀ v : Place F, 0 < v (θ.equivFun.symm (x.2 0 0))) (J : ℕ)
    (seed : (Fin n → ℚ) × ℚ)
    (initial : PeriodPowerMajorized θ I (θ.equivFun.symm (x.2 0 0)) hH (2^J) seed)
    (answers : AllowedAnswers SamplingAndCoins) :
    let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
    let D : Matrix (Fin n) (Fin n) ℚ := .of (periodSharpRows p n (writeCells A))
    let alg := periodRankOneChain p T D x J seed
    alg.Abides answers (OnInstance n) (fun opt => ∀ next, opt = some next →
      PeriodPowerMajorized θ I (θ.equivFun.symm (x.2 0 0)) hH 1 next ∧
        next.2 = periodRootScale p n seed.2 J) ∧
      alg.prob gauss (· = none) ≤ 1/2 := by
  let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
  let D : Matrix (Fin n) (Fin n) ℚ := .of (periodSharpRows p n (writeCells A))
  let H := θ.equivFun.symm (x.2 0 0)
  let good (j : ℕ) (a : (Fin n → ℚ) × ℚ) :=
    PeriodPowerMajorized θ I H hH (2^(J-j)) a ∧ a.2 = periodRootScale p n seed.2 j
  let trial (j : ℕ) (a : (Fin n → ℚ) × ℚ) := periodRootPowerAlg p T D x (2^(J-(j+1))) a
  let step (j : ℕ) (state : Option ((Fin n → ℚ) × ℚ)) :=
    state.elim (pure none) fun a => Alg.tries (J+1) (trial j a)
  let alg := Alg.forEach (List.range J) (some seed) step
  have init : good 0 seed := ⟨by simpa only [Nat.sub_zero] using initial, rfl⟩
  have localStep (j : ℕ) (hj : j < J) (a : (Fin n → ℚ) × ℚ) (ha : good j a)
      (ans : AllowedAnswers SamplingAndCoins) :
      (step j (some a)).Abides ans (OnInstance n) (fun o => ∀ b ∈ o, good (j+1) b) ∧
        (step j (some a)).prob gauss (· = none) ≤ (1/2)^(J+1) := by
    have exponent : 2^(J-j) = 2*2^(J-(j+1)) := by
      have eq : J-j = (J-(j+1))+1 := by omega
      rw [eq, pow_succ, mul_comm]
    have before := ha.1
    rw [exponent] at before
    obtain ⟨asks, prob, sound⟩ := periodRootPowerAlg_spec hz pres size realField x I hne basis hH
      (2^(J-(j+1))) a before ans
    change (Alg.tries (J+1) (trial j a)).Abides ans (OnInstance n)
      (fun o => ∀ b ∈ o, good (j+1) b) ∧ _
    refine ⟨Alg.Abides.tries ⟨?_,asks⟩, Alg.prob_tries prob⟩
    intro o out b ok
    obtain ⟨g,scale,_⟩ := sound o out b ok
    exact ⟨g, scale.trans (by rw [ha.2, periodRootScale])⟩
  let safe (u : List ℕ) (o : Option ((Fin n → ℚ) × ℚ)) := ∀ b ∈ o, good u.length b
  have safe₀ : safe [] (some seed) := by
    intro a ha
    exact Option.some.inj ha ▸ init
  have invariant : alg.Abides answers (OnInstance n) (safe (List.range J)) := by
    apply Alg.Abides.forEach safe safe₀
    intro u j v o e h
    obtain ⟨rfl,hj⟩ := List.range_eq_append_cons e
    cases o with
    | none =>
      change (pure none : Alg SamplingAndCoins (Option ((Fin n → ℚ) × ℚ))).Abides _ _ _
      exact ⟨by intro o out; simp [Alg.out_pure.mp out, safe], Alg.Asks.pure⟩
    | some a =>
      simpa only [safe, List.length_append, List.length_singleton] using
        (localStep u.length hj a (h a rfl) answers).1
  let success (u : List ℕ) (o : Option ((Fin n → ℚ) × ℚ)) := ∃ a, o = some a ∧ good u.length a
  have bad : (Alg.pr (gauss.fn 0) alg (fun o => ¬success (List.range J) o)) ≤
      ((List.range J).map (fun _ => (1/2 : ℝ≥0∞)^(J+1))).sum := by
    apply Alg.prob_forEach_le success (fun _ => (1/2 : ℝ≥0∞)^(J+1))
      (show success [] (some seed) from ⟨seed,rfl,init⟩)
    intro u j v o e successBefore
    obtain ⟨rfl,hj⟩ := List.range_eq_append_cons e
    obtain ⟨a,rfl,ha⟩ := successBefore
    obtain ⟨hs,hfail⟩ := localStep u.length hj a ha gauss.ans
    refine (Alg.prob_mono ?_).trans hfail
    rintro (_ | b) out fail
    · rfl
    · have g := hs.sure _ out b rfl
      exact (fail ⟨b,rfl,by simpa only [List.length_append, List.length_singleton] using g⟩).elim
  refine ⟨⟨?_,invariant.asks⟩, ?_⟩
  · intro opt out a eq
    have g := invariant.sure opt out a eq
    simpa only [List.length_range, good, Nat.sub_self, pow_zero] using g
  · refine (Alg.prob_mono (fun o _ ho => ?_)).trans (bad.trans ?_)
    · rintro ⟨a,h,_⟩
      rw [ho] at h
      contradiction
    · simpa only [List.map_const', List.sum_replicate, List.length_range, nsmul_eq_mul] using failureBudget J

end PrimeFiltration.RankOne
