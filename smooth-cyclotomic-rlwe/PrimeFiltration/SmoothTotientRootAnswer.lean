import PrimeFiltration.PrimePowerRootAnswer
import PrimeFiltration.SmoothTotientRootPowerTrial

namespace PrimeFiltration

open QL QL.P01 OneField Module NumberField Matrix Finset RankOne

variable {p n : ℕ} [NeZero p] {K : Type} [Field K] [NumberField K]
    {F : IntermediateField ℚ K} {θ : Basis (Fin n) ℚ F}
    {T : Fin n → Fin n → Fin n → ℚ} [IsTotallyReal F]

/-- An accepted state is recovered from integer coordinates bounded solely
by the fixed written basis and metric at that power and the new scale. -/
theorem smoothRootPowerAlg_answer (short : ∀ (v : Place F) j, |v (θ j)| ≤ (p : ℝ))
    (B₀ : Basis (Fin n) ℤ (𝓞 F)) (hB₀ : ∀ i, (B₀ i : F) = θ i)
    (hT : IsMultiplicationTable θ T) (one : Fin n → ℚ) (hOne : θ.equivFun.symm one = 1)
    (x : WrittenLattice n 1) (I : FractionalIdealOf F) (hne : I ≠ 0)
    (basis : Submodule.span ℤ (Set.range (idealVector θ x 0)) =
      (I : Submodule (𝓞 F) F).restrictScalars ℤ)
    (hH : ∀ v : Place F, 0 < v (θ.equivFun.symm (x.2 0 0))) (k : ℕ)
    (state ans : (Fin n → ℚ) × ℚ) (hs : 0 < state.2) (answers : AllowedAnswers SamplingAndCoins) :
        let trial := smoothRootPowerAlg p T one x k state
    let d := tableRootPowerData T one x k
    trial.Out answers (some ans) →
      ∃ y : Fin n → ℤ, ans.1 = (4 : ℚ) • tableLatticeAnswer T (fun j (_ : Fin 1) => d.2 j) y 0 ∧ ∀ j,
        |(y j : ℝ)| ≤ (ans.2 : ℝ)*(periodCoeffBound p d.1 : ℝ)*(periodCoeffBound p (d.2 j) : ℝ) := by
  let d := tableRootPowerData T one x k
  let H := θ.equivFun.symm (x.2 0 0)
  let ρ := periodRootTolerance (n*p) n state.2
  obtain ⟨eq, he⟩ := tableRootPowerData_spec hT one hOne B₀ hB₀ x I hne basis k
  have height (v : Place F) : 0 < v (θ.equivFun.symm d.1) := by rw [eq, map_pow]; exact pow_pos (hH v) _
  let M := powerLine (I^k) (θ.equivFun.symm d.1) height 2
  have : M.Full := HermitianLattice.full_ofIdeals (fun _ => pow_ne_zero _ (pow_ne_zero _ hne)) _
  have e : IsZBasis (sharpMod M.carrierModule) (fun j _ => θ.equivFun.symm (d.2 j)) := he
  have dn : finrank ℚ F = n := by simpa using Module.finrank_eq_card_basis θ
  have hn : 0 < n := dn ▸ finrank_pos
  have pρ : 0 < ρ := (periodRootTolerance_spec (n*p) n (Nat.mul_pos hn (NeZero.pos p)) hn hs).1
  change (smoothRootPowerAlg p T one x k state).Out answers (some ans) →
    ∃ y : Fin n → ℤ, ans.1 = (4 : ℚ) • tableLatticeAnswer T (fun j (_ : Fin 1) => d.2 j) y 0 ∧ ∀ j,
      |(y j : ℝ)| ≤ (ans.2 : ℝ)*(periodCoeffBound p d.1 : ℝ)*(periodCoeffBound p (d.2 j) : ℝ)
  intro out
  obtain ⟨y, ok⟩ := smoothRootAlg_out p T d.2 d.1 state.1 state.2 answers _ out
  dsimp only [smoothRootOutput] at ok
  split at ok
  next accepts =>
    have err := (primePowerRootAccept_iff hT d.1 (tableLatticeAnswer T (fun j (_ : Fin 1) => d.2 j) y 0) ρ).1 accepts
    have decode := tableLatticeAnswer_eq hT (fun j (_ : Fin 1) => d.2 j) y
    have bound := tableRootAnswerBound short (M := M) d.2 e d.1 y ρ pρ.le (fun v => (height v).le) (by
      rw [← decode]
      exact err)
    cases Option.some.inj ok
    refine ⟨y,rfl,fun j => (bound j).trans ?_⟩
    have h (z : Fin n → ℚ) : 0 ≤ (periodCoeffBound p z : ℝ) := by
      exact Rat.cast_nonneg.2 (by unfold periodCoeffBound; positivity)
    have scale : 5*(ρ : ℝ) ≤ ((20*ρ : ℚ) : ℝ) := by push_cast; linarith [show (0 : ℝ) < ρ from Rat.cast_pos.2 pρ]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right scale (h d.1)) (h (d.2 j))
  next _ => contradiction


end PrimeFiltration
