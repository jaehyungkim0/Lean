import PrimeFiltration.PeriodRootPowerSpec
import PrimeFiltration.PeriodRootAnswerBound

namespace PrimeFiltration.RankOne
open QL QL.P01 OneField Module NumberField Matrix

variable {p n : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ F} {A : Fin n → Finset (ZMod p)} [IsTotallyReal F]

/-- An accepted state is recovered from integer coordinates bounded solely
by the fixed written basis and metric at that power and the new scale. -/
theorem periodRootPowerAlg_answer (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ F θ A)
    (size : ∀ i, (A i).card = finrank F K)
    (realField : ∀ w : F →+* ℂ, ∃ v : F →+* ℝ, w = Complex.ofRealHom.comp v)
    (x : WrittenLattice n 1) (I : FractionalIdealOf F) (hne : I ≠ 0)
    (basis : Submodule.span ℤ (Set.range (idealVector θ x 0)) =
      (I : Submodule (𝓞 F) F).restrictScalars ℤ)
    (hH : ∀ v : Place F, 0 < v (θ.equivFun.symm (x.2 0 0))) (k : ℕ)
    (state ans : (Fin n → ℚ) × ℚ) (hs : 0 < state.2) (answers : AllowedAnswers SamplingAndCoins) :
    let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
    let D : Matrix (Fin n) (Fin n) ℚ := .of (periodSharpRows p n (writeCells A))
    let trial := periodRootPowerAlg p T D x k state
    let d := periodRootPowerData T D x k
    trial.Out answers (some ans) →
      ∃ y : Fin n → ℤ, ans.1 = (4 : ℚ) • periodLineAnswer T d.2 y ∧ ∀ j,
        |(y j : ℝ)| ≤ (ans.2 : ℝ)*(periodCoeffBound p d.1 : ℝ)*(periodCoeffBound p (d.2 j) : ℝ) := by
  let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
  let D : Matrix (Fin n) (Fin n) ℚ := .of (periodSharpRows p n (writeCells A))
  let d := periodRootPowerData T D x k
  let H := θ.equivFun.symm (x.2 0 0)
  let ρ := periodRootTolerance p n state.2
  obtain ⟨eq, he⟩ := periodRootPowerData_spec hz pres size x I hne basis k
  have height (v : Place F) : 0 < v (θ.equivFun.symm d.1) := by rw [eq, map_pow]; exact pow_pos (hH v) _
  let M := powerLine (I^k) (θ.equivFun.symm d.1) height 2
  have : M.Full := HermitianLattice.full_ofIdeals (fun _ => pow_ne_zero _ (pow_ne_zero _ hne)) _
  have e : IsZBasis (sharpMod M.carrierModule) (fun j _ => θ.equivFun.symm (d.2 j)) := he
  have dn : finrank ℚ F = n := by simpa using Module.finrank_eq_card_basis θ
  have hn : 0 < n := dn ▸ finrank_pos
  have pρ : 0 < ρ := (periodRootTolerance_spec p n (Fact.out : p.Prime).pos hn hs).1
  change (periodRootPowerAlg p T D x k state).Out answers (some ans) →
    ∃ y : Fin n → ℤ, ans.1 = (4 : ℚ) • periodLineAnswer T d.2 y ∧ ∀ j,
      |(y j : ℝ)| ≤ (ans.2 : ℝ)*(periodCoeffBound p d.1 : ℝ)*(periodCoeffBound p (d.2 j) : ℝ)
  intro out
  obtain ⟨y, ok⟩ := periodRootAlg_out p T d.2 d.1 state.1 state.2 answers _ out
  dsimp only [periodRootOutput] at ok
  split at ok
  next accepts =>
    have err := (periodRootAccept_iff hz pres size realField d.1 (periodLineAnswer T d.2 y) ρ).1 accepts
    have decode := periodLineAnswer_eq hz pres size d.2 y
    have bound := periodRootAnswerBound hz pres (M := M) d.2 e d.1 y ρ pρ.le (fun v => (height v).le) (by
      rw [← decode]
      exact err)
    cases Option.some.inj ok
    refine ⟨y,rfl,fun j => (bound j).trans ?_⟩
    have h (z : Fin n → ℚ) : 0 ≤ (periodCoeffBound p z : ℝ) := by
      exact Rat.cast_nonneg.2 (by unfold periodCoeffBound; positivity)
    have scale : 5*(ρ : ℝ) ≤ ((20*ρ : ℚ) : ℝ) := by push_cast; linarith [show (0 : ℝ) < ρ from Rat.cast_pos.2 pρ]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right scale (h d.1)) (h (d.2 j))
  next _ => contradiction

end PrimeFiltration.RankOne
