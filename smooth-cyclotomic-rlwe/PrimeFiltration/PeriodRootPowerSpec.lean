import PrimeFiltration.PeriodRootPowerData
import PrimeFiltration.PeriodRootAlg

namespace PrimeFiltration.RankOne
open QL QL.P01 OneField Module NumberField Matrix
open scoped MatrixOrder ENNReal

variable {p n : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ F} {A : Fin n → Finset (ZMod p)} [IsTotallyReal F]

omit [IsTotallyReal F] in
private theorem powerLine_iterate (I : FractionalIdealOf F) (H H' : F)
    (pos : ∀ v : Place F, 0 < v H) (pos' : ∀ v : Place F, 0 < v H')
    (k l : ℕ) (h : H' = H^k) :
    powerLine (I^k) H' pos' l = powerLine I H pos (k*l) := by
  subst H'
  apply HermitianLattice.ext
  · change directSumOfIdeals (fun _ : Fin 1 => (I^k)^l) =
      directSumOfIdeals (fun _ : Fin 1 => I^(k*l))
    simp only [pow_mul]
  · apply Metric.ext
    funext v
    ext i j
    change v ((H^k)^l) = v (H^(k*l))
    rw [pow_mul]

/-- A majorization assertion for a written answer on the exact line power. -/
def PeriodPowerMajorized (θ : Basis (Fin n) ℚ F) (I : FractionalIdealOf F) (H : F)
    (pos : ∀ v : Place F, 0 < v H) (k : ℕ) (x : (Fin n → ℚ) × ℚ) : Prop :=
  (powerLine I H pos k).IsIntegralForm (formMatrix (θ.equivFun.symm x.1)) ∧
    0 < x.2 ∧ ∀ v : Place F, v (θ.equivFun.symm x.1) ≤ (x.2 : ℝ) * (v H)^k

/-- The state transition at a specified exponent is one written Gaussian
query, followed by the exact scalar test. -/
noncomputable def periodRootPowerAlg {n : ℕ} (p : ℕ) (T : Fin n → Fin n → Fin n → ℚ)
    (D : Matrix (Fin n) (Fin n) ℚ) (x : WrittenLattice n 1) (k : ℕ)
    (state : (Fin n → ℚ) × ℚ) : Alg SamplingAndCoins (Option ((Fin n → ℚ) × ℚ)) :=
  let d := periodRootPowerData T D x k
  periodRootAlg p T d.2 d.1 state.1 state.2

theorem periodRootPowerAlg_feas {Γ : Ctx} {p n k : Γ.ι → ℕ} (cs : ℕ)
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {D : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℚ} {x : ∀ i, WrittenLattice (n i) 1}
    {state : ∀ i, (Fin (n i) → ℚ) × ℚ}
    (hp : Poly Γ p) (hn : PolyU Γ n) (hk : PolyU Γ k) (hT : Poly Γ T)
    (hD : Poly Γ D) (hx : Poly Γ x) (hs : Poly Γ state) :
    Feas Γ (fun _ => baseAns cs) fun i =>
      periodRootPowerAlg (p i) (T i) (D i) (x i) (k i) (state i) := by
  have d := periodRootPowerData_poly hn hk hT hD hx
  exact periodRootAlg_feas cs hp hn hT d.snd d.fst hs.fst hs.snd

set_option maxHeartbeats 1000000 in
/-- The lower exponent is taken in the original line. The written trial
computes its own sharp basis, asks a valid query, and has a sound
square-root output whenever it accepts. -/
theorem periodRootPowerAlg_spec (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ F θ A)
    (size : ∀ i, (A i).card = finrank F K)
    (realField : ∀ w : F →+* ℂ, ∃ v : F →+* ℝ, w = Complex.ofRealHom.comp v)
    (x : WrittenLattice n 1) (I : FractionalIdealOf F) (hne : I ≠ 0)
    (basis : Submodule.span ℤ (Set.range (idealVector θ x 0)) =
      (I : Submodule (𝓞 F) F).restrictScalars ℤ)
    (hH : ∀ v : Place F, 0 < v (θ.equivFun.symm (x.2 0 0))) (k : ℕ)
    (state : (Fin n → ℚ) × ℚ)
    (good : PeriodPowerMajorized θ I (θ.equivFun.symm (x.2 0 0)) hH (2*k) state)
    (answers : AllowedAnswers SamplingAndCoins) :
    let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
    let D : Matrix (Fin n) (Fin n) ℚ := .of (periodSharpRows p n (writeCells A))
    let trial := periodRootPowerAlg p T D x k state
    trial.Asks answers (OnInstance n) ∧ trial.prob gauss (· = none) ≤ 1/2 ∧
      trial.Sure answers (fun opt => ∀ next, opt = some next →
        PeriodPowerMajorized θ I (θ.equivFun.symm (x.2 0 0)) hH k next ∧
        next.2 = 20 * periodRootTolerance p n state.2 ∧
        (next.2 : ℝ) ≤ 320*(p : ℝ)*n*√(periodRootLog n : ℝ)*√(state.2 : ℝ)) := by
  let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
  let D : Matrix (Fin n) (Fin n) ℚ := .of (periodSharpRows p n (writeCells A))
  let d := periodRootPowerData T D x k
  let H := θ.equivFun.symm (x.2 0 0)
  let H' := θ.equivFun.symm d.1
  have dn : finrank ℚ F = n := by simpa using Module.finrank_eq_card_basis θ
  have hn : 1 ≤ n := dn ▸ finrank_pos
  obtain ⟨eq, he⟩ := periodRootPowerData_spec hz pres size x I hne basis k
  have eq : H' = H^k := eq
  have hp (v : Place F) : 0 < v H' := by rw [eq, map_pow]; exact pow_pos (hH v) _
  have upper : powerLine (I^k) H' hp 2 = powerLine I H hH (2*k) := by
    rw [powerLine_iterate I H H' hH hp k 2 eq, mul_comm]
  have lower : powerLine (I^k) H' hp 1 = powerLine I H hH k := by
    rw [powerLine_iterate I H H' hH hp k 1 eq, mul_one]
  have integral : (powerLine (I^k) H' hp 2).IsIntegralForm (formMatrix (θ.equivFun.symm state.1)) :=
    upper ▸ good.1
  have major (v : Place F) : v (θ.equivFun.symm state.1) ≤ (state.2 : ℝ) * (v H')^2 := by
    rw [eq, map_pow, ← pow_mul, mul_comm k 2]
    exact good.2.2 v
  have query := periodRootQuery_trial hz pres size realField (I^k) (pow_ne_zero _ hne) d.2
    d.1 state.1 state.2 good.2.1 hp he integral major
  refine ⟨periodRootAlg_asks p T d.2 d.1 state.1 state.2 answers query.1 hn,
    periodRootAlg_reject p T d.2 d.1 state.1 state.2 query.1 query.2.2, ?_⟩
  intro opt out next accepted
  obtain ⟨y, arg⟩ := periodRootAlg_out p T d.2 d.1 state.1 state.2 answers opt out
  have ok := arg.trans accepted
  have result := periodRootOutput_spec hz pres size realField (I^k) (pow_ne_zero _ hne)
    good.2.1 hp he y next ok
  have scaleEq : next.2 = 20 * periodRootTolerance p n state.2 := by
    dsimp only [periodRootOutput] at ok
    split at ok
    · exact (congrArg Prod.snd (Option.some.inj ok)).symm
    · contradiction
  refine ⟨⟨lower ▸ result.1, result.2.1, ?_⟩, scaleEq, result.2.2.2⟩
  intro v
  have posSem := Matrix.le_iff.1 (result.2.2.1 v)
  have diag := posSem.diag_nonneg (i := 0)
  change 0 ≤ v ((next.2 : F)*H') - v (θ.equivFun.symm next.1) at diag
  rw [map_mul, map_ratCast, eq, map_pow] at diag
  exact sub_nonneg.1 diag

end PrimeFiltration.RankOne
