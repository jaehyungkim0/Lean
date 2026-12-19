import PrimeFiltration.PrimePowerRootPowerTrial
import PrimeFiltration.PrimePowerRounding
import PrimeFiltration.PeriodRootPowerAnswer

namespace PrimeFiltration

open QL QL.P01 OneField Module NumberField Matrix Finset RankOne

section

variable {m n : ℕ} [NeZero m] {K : Type} [Field K] [NumberField K]
    {ζ : K} {F : IntermediateField ℚ K} {θ : Basis (Fin n) ℚ F} {A : Fin n → Finset (ZMod m)}

theorem primePowerCoeffBound_spec (hz : IsPrimitiveRoot ζ m)
    (pres : IsPrimePowerPeriodPresentation ζ F θ A) (x : Fin n → ℚ) (v : Place F) :
    |v (θ.equivFun.symm x)| ≤ periodCoeffBound m x := by
  have size (j : Fin n) : |v (θ j)| ≤ m :=
    (Finset.single_le_sum (f := fun i => |v (θ i)|) (fun _ _ => abs_nonneg _) (mem_univ j)).trans
      (primePower_periodRowBound hz pres v)
  rw [Basis.equivFun_symm_apply, map_sum]
  unfold periodCoeffBound
  push_cast
  refine (abs_sum_le_sum_abs ..).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [Rat.smul_def, map_mul, map_ratCast, abs_mul, mul_comm (m : ℝ)]
  exact mul_le_mul_of_nonneg_left (size j) (abs_nonneg _)

omit [NeZero m] in
theorem tableCoeffBound_spec (size : ∀ (v : Place F) j, |v (θ j)| ≤ (m : ℝ))
    (x : Fin n → ℚ) (v : Place F) :
    |v (θ.equivFun.symm x)| ≤ periodCoeffBound m x := by
  rw [Basis.equivFun_symm_apply, map_sum]
  unfold periodCoeffBound
  push_cast
  refine (abs_sum_le_sum_abs ..).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [Rat.smul_def, map_mul, map_ratCast, abs_mul, mul_comm (m : ℝ)]
  exact mul_le_mul_of_nonneg_left (size v j) (abs_nonneg _)


variable [IsTotallyReal F]

/-- Every sample meeting the all-place acceptance bound has bounded
integer coordinates in the supplied sharp-module basis. -/
theorem primePowerRootAnswerBound (hz : IsPrimitiveRoot ζ m) (pres : IsPrimePowerPeriodPresentation ζ F θ A)
    {M : HermitianLattice F (Fin 1)} [M.Full] (E : Matrix (Fin n) (Fin n) ℚ)
    (he : IsZBasis (sharpMod M.carrierModule) (fun j _ => θ.equivFun.symm (E j)))
    (h : Fin n → ℚ) (y : Fin n → ℤ) (ρ : ℚ) (hρ : 0 ≤ ρ)
    (hH : ∀ v : Place F, 0 ≤ v (θ.equivFun.symm h))
    (close : ∀ v : Place F,
      |v (ofCoordsOn (fun j (_ : Fin 1) => θ.equivFun.symm (E j)) y 0) -
        4*(ρ : ℝ)*v (θ.equivFun.symm h)| ≤ (ρ : ℝ)*v (θ.equivFun.symm h))
    (j : Fin n) :
    |(y j : ℝ)| ≤ 5*(ρ : ℝ)*(periodCoeffBound m h : ℝ)*(periodCoeffBound m (E j) : ℝ) := by
  let e (i : Fin n) (_ : Fin 1) := θ.equivFun.symm (E i)
  let χ := ofCoordsOn e y 0
  let H := θ.equivFun.symm h
  let rhs := 5*(ρ : ℝ)*(periodCoeffBound m h : ℝ)*(periodCoeffBound m (E j) : ℝ)
  have coord := congrFun (he.trVal_ofCoordsOn y) j
  change tr (ofCoordsOn e y ⬝ᵥ e j) = (y j : ℚ) at coord
  simp only [dotProduct, Fin.sum_univ_one, e] at coord
  have idealCoord : (tr (χ * θ.equivFun.symm (E j)) : ℝ) = y j := by exact_mod_cast coord
  rw [← idealCoord, tr_eq_mean]
  have ρ0 : (0 : ℝ) ≤ ρ := Rat.cast_nonneg.2 hρ
  have χBound (v : Place F) : |v χ| ≤ 5*(ρ : ℝ)*(periodCoeffBound m h : ℝ) := by
    have near : |v χ - 4*(ρ : ℝ)*v H| ≤ (ρ : ℝ)*v H := close v
    have mid : 0 ≤ (ρ : ℝ)*v H := mul_nonneg ρ0 (hH v)
    have value : |v χ| ≤ 5*(ρ : ℝ)*v H := by
      rcases abs_le.1 near with ⟨lo,hi⟩
      exact abs_le.2 ⟨by linarith, by linarith⟩
    have Hbound : v H ≤ (periodCoeffBound m h : ℝ) :=
      (le_abs_self _).trans (primePowerCoeffBound_spec hz pres h v)
    exact value.trans (mul_le_mul_of_nonneg_left Hbound (by positivity))
  have absolute (v : Place F) : |v (χ * θ.equivFun.symm (E j))| ≤ rhs := by
    rw [map_mul, abs_mul]
    exact mul_le_mul (χBound v) (primePowerCoeffBound_spec hz pres (E j) v)
      (abs_nonneg _) ((abs_nonneg _).trans (χBound v))
  apply abs_le.2
  constructor
  · apply neg_le.mp
    rw [← mean_neg]
    exact mean_le_of_le fun v => (neg_le_abs _).trans (absolute v)
  · exact mean_le_of_le fun v => (le_abs_self _).trans (absolute v)

omit [NeZero m] in
/-- Every sample meeting the all-place acceptance bound has bounded
integer coordinates in the supplied sharp-module basis. -/
theorem tableRootAnswerBound (size : ∀ (v : Place F) j, |v (θ j)| ≤ (m : ℝ))
    {M : HermitianLattice F (Fin 1)} [M.Full] (E : Matrix (Fin n) (Fin n) ℚ)
    (he : IsZBasis (sharpMod M.carrierModule) (fun j _ => θ.equivFun.symm (E j)))
    (h : Fin n → ℚ) (y : Fin n → ℤ) (ρ : ℚ) (hρ : 0 ≤ ρ)
    (hH : ∀ v : Place F, 0 ≤ v (θ.equivFun.symm h))
    (close : ∀ v : Place F,
      |v (ofCoordsOn (fun j (_ : Fin 1) => θ.equivFun.symm (E j)) y 0) -
        4*(ρ : ℝ)*v (θ.equivFun.symm h)| ≤ (ρ : ℝ)*v (θ.equivFun.symm h))
    (j : Fin n) :
    |(y j : ℝ)| ≤ 5*(ρ : ℝ)*(periodCoeffBound m h : ℝ)*(periodCoeffBound m (E j) : ℝ) := by
  let e (i : Fin n) (_ : Fin 1) := θ.equivFun.symm (E i)
  let χ := ofCoordsOn e y 0
  let H := θ.equivFun.symm h
  let rhs := 5*(ρ : ℝ)*(periodCoeffBound m h : ℝ)*(periodCoeffBound m (E j) : ℝ)
  have coord := congrFun (he.trVal_ofCoordsOn y) j
  change tr (ofCoordsOn e y ⬝ᵥ e j) = (y j : ℚ) at coord
  simp only [dotProduct, Fin.sum_univ_one, e] at coord
  have idealCoord : (tr (χ * θ.equivFun.symm (E j)) : ℝ) = y j := by exact_mod_cast coord
  rw [← idealCoord, tr_eq_mean]
  have ρ0 : (0 : ℝ) ≤ ρ := Rat.cast_nonneg.2 hρ
  have χBound (v : Place F) : |v χ| ≤ 5*(ρ : ℝ)*(periodCoeffBound m h : ℝ) := by
    have near : |v χ - 4*(ρ : ℝ)*v H| ≤ (ρ : ℝ)*v H := close v
    have mid : 0 ≤ (ρ : ℝ)*v H := mul_nonneg ρ0 (hH v)
    have value : |v χ| ≤ 5*(ρ : ℝ)*v H := by
      rcases abs_le.1 near with ⟨lo,hi⟩
      exact abs_le.2 ⟨by linarith, by linarith⟩
    have Hbound : v H ≤ (periodCoeffBound m h : ℝ) :=
      (le_abs_self _).trans (tableCoeffBound_spec size h v)
    exact value.trans (mul_le_mul_of_nonneg_left Hbound (by positivity))
  have absolute (v : Place F) : |v (χ * θ.equivFun.symm (E j))| ≤ rhs := by
    rw [map_mul, abs_mul]
    exact mul_le_mul (χBound v) (tableCoeffBound_spec size (E j) v)
      (abs_nonneg _) ((abs_nonneg _).trans (χBound v))
  apply abs_le.2
  constructor
  · apply neg_le.mp
    rw [← mean_neg]
    exact mean_le_of_le fun v => (neg_le_abs _).trans (absolute v)
  · exact mean_le_of_le fun v => (le_abs_self _).trans (absolute v)

end

variable {p a n : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p^(a+1)} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ F} {A : Fin n → Finset (ZMod (p^(a+1)))}
    {T : Fin n → Fin n → Fin n → ℚ} [IsTotallyReal F]

omit [IsCyclotomicExtension {p^(a+1)} ℚ K] in
/-- An accepted state is recovered from integer coordinates bounded solely
by the fixed written basis and metric at that power and the new scale. -/
theorem primePowerRootPowerAlg_answer (hz : IsPrimitiveRoot ζ (p^(a+1)))
    (pres : IsPrimePowerPeriodPresentation ζ F θ A) (traceData : PrimePowerRealTraceData p a θ)
    (hT : IsMultiplicationTable θ T)
    (x : WrittenLattice n 1) (I : FractionalIdealOf F) (hne : I ≠ 0)
    (basis : Submodule.span ℤ (Set.range (idealVector θ x 0)) =
      (I : Submodule (𝓞 F) F).restrictScalars ℤ)
    (hH : ∀ v : Place F, 0 < v (θ.equivFun.symm (x.2 0 0))) (k : ℕ)
    (state ans : (Fin n → ℚ) × ℚ) (hs : 0 < state.2) (answers : AllowedAnswers SamplingAndCoins) :
        let trial := primePowerRootPowerAlg p T x k state
    let d := primePowerRootPowerData T x k
    trial.Out answers (some ans) →
      ∃ y : Fin n → ℤ, ans.1 = (4 : ℚ) • primePowerLatticeAnswer T (fun j (_ : Fin 1) => d.2 j) y 0 ∧ ∀ j,
        |(y j : ℝ)| ≤ (ans.2 : ℝ)*(periodCoeffBound (p^(a+1)) d.1 : ℝ)*(periodCoeffBound (p^(a+1)) (d.2 j) : ℝ) := by
  let d := primePowerRootPowerData T x k
  let H := θ.equivFun.symm (x.2 0 0)
  let ρ := periodRootTolerance (primePowerWrittenTraceDenominator T*p) n state.2
  obtain ⟨B₀, hB₀⟩ := pres.2.1
  have hOne := primePowerUnitRow_eq hT traceData
  have clear := primePowerTraceDenominator_spec traceData B₀ hB₀
  rw [← primePowerWrittenTraceDenominator_eq hT traceData] at clear
  have widePos : 0 < primePowerWrittenTraceDenominator T*p := Nat.mul_pos clear.1 (Fact.out : p.Prime).pos
  let : NeZero (p^(a+1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  obtain ⟨eq, he⟩ := primePowerRootPowerData_spec hT hOne B₀ hB₀ x I hne basis k
  have height (v : Place F) : 0 < v (θ.equivFun.symm d.1) := by rw [eq, map_pow]; exact pow_pos (hH v) _
  let M := powerLine (I^k) (θ.equivFun.symm d.1) height 2
  have : M.Full := HermitianLattice.full_ofIdeals (fun _ => pow_ne_zero _ (pow_ne_zero _ hne)) _
  have e : IsZBasis (sharpMod M.carrierModule) (fun j _ => θ.equivFun.symm (d.2 j)) := he
  have dn : finrank ℚ F = n := by simpa using Module.finrank_eq_card_basis θ
  have hn : 0 < n := dn ▸ finrank_pos
  have pρ : 0 < ρ := (periodRootTolerance_spec (primePowerWrittenTraceDenominator T*p) n widePos hn hs).1
  change (primePowerRootPowerAlg p T x k state).Out answers (some ans) →
    ∃ y : Fin n → ℤ, ans.1 = (4 : ℚ) • primePowerLatticeAnswer T (fun j (_ : Fin 1) => d.2 j) y 0 ∧ ∀ j,
      |(y j : ℝ)| ≤ (ans.2 : ℝ)*(periodCoeffBound (p^(a+1)) d.1 : ℝ)*(periodCoeffBound (p^(a+1)) (d.2 j) : ℝ)
  intro out
  obtain ⟨y, ok⟩ := primePowerRootAlg_out p T d.2 d.1 state.1 state.2 answers _ out
  dsimp only [primePowerRootOutput] at ok
  split at ok
  next accepts =>
    have err := (primePowerRootAccept_iff hT d.1 (primePowerLatticeAnswer T (fun j (_ : Fin 1) => d.2 j) y 0) ρ).1 accepts
    have decode := primePowerLatticeAnswer_eq hT hOne (fun j (_ : Fin 1) => d.2 j) y
    have bound := primePowerRootAnswerBound hz pres (M := M) d.2 e d.1 y ρ pρ.le (fun v => (height v).le) (by
      rw [← decode]
      exact err)
    cases Option.some.inj ok
    refine ⟨y,rfl,fun j => (bound j).trans ?_⟩
    have h (z : Fin n → ℚ) : 0 ≤ (periodCoeffBound (p^(a+1)) z : ℝ) := by
      exact Rat.cast_nonneg.2 (by unfold periodCoeffBound; positivity)
    have scale : 5*(ρ : ℝ) ≤ ((20*ρ : ℚ) : ℝ) := by push_cast; linarith [show (0 : ℝ) < ρ from Rat.cast_pos.2 pρ]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right scale (h d.1)) (h (d.2 j))
  next _ => contradiction

end PrimeFiltration
