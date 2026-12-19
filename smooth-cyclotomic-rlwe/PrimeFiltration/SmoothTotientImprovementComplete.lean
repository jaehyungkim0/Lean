import PrimeFiltration.SmoothTotientImprovementSearch
import PrimeFiltration.TableImprovementFlag
import PrimeFiltration.PeriodImprovementComplete

namespace PrimeFiltration

open QL QL.P01 QL.Shape QL.Square QL.Descent Matrix Module NumberField OneField
open scoped ENNReal

/-- Start the improvement search from the actual written Weyl lattice.
The line branch returns the saturated cut in the original lattice. -/
noncomputable def smoothImprovementComplete {n r u δ g j : ℕ} [Part3.Apps] [Pow2Rule]
    (hg : g ∈ Set.Ioo 0 δ) (attempts p Θ : ℕ) (table : Fin n → Fin n → Fin n → ℚ) (one : Fin n → ℚ) (x : WrittenLattice n δ)
    (e : Fin r ≃ SST ((2*j) • ω δ g)) (f : Fin u ≃ SST (j • ω δ g))
    (a₀ s : ℚ) (q G : WrittenCovariance (n := n) (r := r)) (χ : Fin r → Fin n → ℚ) :
    Alg (WrittenImprovementSig n) (Option (WrittenImprovementOutput n r δ)) :=
  let W := tableWrittenWeylLattice table one x ((2*j) • ω δ g) e
  let run := smoothImprovementSearch (hg := hg) attempts p Θ table one x e f a₀ s
    (periodQuadricMass Θ s) W.2 q G χ (writtenLatticeCarrier W)
  run.andThen fun r => Alg.step [] (some (r.map id (tableImprovementFlag hg table x e)))

variable {n r u δ g j p Θ D : ℕ} [NeZero p] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {E : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ E}
    {table : Fin n → Fin n → Fin n → ℚ} [IsTotallyReal E]
    [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]

set_option maxHeartbeats 2000000 in
theorem smoothImprovementComplete_spec (hz : IsPrimitiveRoot ζ p)
    (B : Basis (Fin n) ℤ (𝓞 E)) (hB : ∀ i, (B i : E) = θ i)
    (short : ∀ v : Place E, ∑ j, |v (θ j)| ≤ (n*p : ℝ))
    (hT : IsMultiplicationTable θ table) (one : Fin n → ℚ) (hOne : θ.equivFun.symm one = 1)
    (x : WrittenLattice n δ) (U : LatData E (Fin δ)) (hx : IsEncodingOf θ x U.lat)
    (v₀ : Place E) (hg : g ∈ Set.Ioo 0 δ) (hj : 2 ≤ j) (bound : r*n ≤ D)
    (e : Fin r ≃ SST ((2*j) • ω δ g)) (f : Fin u ≃ SST (j • ω δ g))
    (q G : WrittenCovariance (n := n) (r := r)) (χ : Fin r → Fin n → ℚ)
    {s a₀ : ℚ} (hs : 0 < s) (ha₀ : 1 ≤ a₀) (haΘ : a₀ ≤ Θ)
    (pol : IsPow2 (Θ : ℚ)) (large : 264 ≤ Θ)
    (axisBudget : 2048*((n*p^2 : ℕ) : ℝ)*(finrank ℚ E : ℝ)^2 ≤ 9*(Θ : ℝ))
    (tailBudget : let C := calculus U hg j
      2^(2*C.t)*Real.log (80*(finrank ℚ E : ℝ)*C.nZ)*
        (128*((n*p^2 : ℕ) : ℝ)*(finrank ℚ E : ℝ)^2) ≤ Θ)
    (quadric : PeriodQuadricResult (calculus U hg j) Θ (periodQuadricLevel Θ s) (periodQuadricCenterScale Θ s)
      (fun i => θ.equivFun.symm (χ (e.symm i))) (decodeTableauForm θ e q) (decodeTableauForm θ e G))
    (dx : 0 < periodQuadricMass Θ s)
    (budget : (17/2)*(4*Real.sqrt (n : ℝ))^2*(p : ℝ)*Real.exp (-2*periodImprovementKappa Θ)*
      periodImprovementCountBound (n*p) (finrank ℚ E) Θ ≤ 1/8)
    (laws : Laws (writtenPlaneSig n)) (failure : ℝ)
    (plane : ∀ t, ∀ μ ∈ laws (writtenImprovementPlaneQuery Θ t),
      μ.prob {a | ¬WrittenPlaneReply.Correct θ Θ pol a₀ t a} ≤ failure)
    (accurate : failure ≤ 1/32) (attempts : ℕ) (ans : AllowedAnswers (WrittenImprovementSig n)) :
    let C := calculus U hg j
    let run := smoothImprovementComplete hg attempts p Θ table one x e f a₀ s q G χ
    run.Sure ans (fun out => ∀ (z : WrittenImprovementOutput n r δ), z ∈ out →
      z.elim
        (fun c => C.L.IsMajorized ⟨decodeTableauForm θ e c.1, decodeTableauForm θ e c.2.1, c.2.2⟩ ∧
          c.2.2 = s/(Θ : ℚ)^2)
        (fun Y => ∃ W : U.lat.Saturated, Y.map (periodReadTableau θ (Equiv.refl _)) =
          W.1.restrictScalars ℤ ∧ moduleRank W.1 = g ∧ Real.log (periodQuadricMass Θ s : ℝ) ≤
            2*((2*j : ℕ) : ℝ)*U.lat.metric.degree W.1)) ∧
    run.prob (gauss.add laws) (· = none) ≤ ((r*n : ℕ)+1 : ℝ≥0∞)*(31/32)^attempts := by
  classical
  intro C run
  let ν := (2*j) • ω δ g
  let W := tableWrittenWeylLattice table one x ν e
  let X := writtenLatticeCarrier W
  let search := smoothImprovementSearch (hg := hg) attempts p Θ table one x e f a₀ s
    (periodQuadricMass Θ s) W.2 q G χ X
  have carrier : X.map (periodReadTableau θ e) = (C.L.intersection ⊤).restrictScalars ℤ := by
    have h : X.map (periodReadTableau θ e) = C.L.carrierModule.restrictScalars ℤ := by
      apply writtenLatticeCarrier_map
      intro z
      have eq := (tableWrittenWeylLattice_spec hT one hOne B hB x U hx v₀ ν e).1 z
      rw [HermitianLattice.mem_reindex] at eq
      exact eq
    rw [h]
    ext y
    exact ⟨fun h => ⟨h,Submodule.mem_top⟩,fun h => h.1⟩
  have T_eq : decodeTableauForm θ e W.2 = C.L.T := by
    apply decodeTableauForm_of_matrix
    have eq := tableWrittenWeylMetric_eq hT one hOne x.2 ν e
    rw [primePowerLatDataMetric_eq x U hx v₀] at eq
    exact eq
  obtain ⟨sound,pr⟩ := smoothImprovementSearch_spec hz B hB short hT one hOne x U hx v₀ hg hj bound
    e f q G χ hs ha₀ haΘ pol large axisBudget tailBudget quadric W.2 T_eq X
    (writtenLatticeCarrier_fg W) carrier dx budget laws failure plane accurate attempts ans
  dsimp only [run, smoothImprovementComplete]
  refine ⟨?_, ?_⟩
  · intro o out y hy
    obtain ⟨z,zOut,last⟩ := Alg.out_andThen.1 (Option.mem_def.mp hy ▸ out)
    have spec := sound (some z) zOut z rfl
    have eq := Option.some.inj (Alg.out_step.1 last)
    subst y
    cases z with
    | inl c => exact spec
    | inr w => exact tableImprovementFlag_spec hT x U hx hg hj e w spec.1 spec.2.1 spec.2.2
  · refine (Alg.prob_andThen (r' := 0) pr ?_).trans_eq (add_zero _)
    intro a _
    exact (Alg.prob_eq_zero (ans := (gauss.add laws).ans)
      (fun out ev => fun eq => Option.some_ne_none _ ((Alg.out_step.1 ev).symm.trans eq))).le

end PrimeFiltration
