import PrimeFiltration.SmoothTotientImprovementComplete
import PrimeFiltration.PeriodImprovementCalls

namespace PrimeFiltration

open QL QL.P01 QL.Shape QL.Square QL.Descent Matrix Module NumberField OneField

theorem smoothImprovementDraw_plane_input {n r u δ g j : ℕ} [Part3.Apps] [Pow2Rule]
    (p Θ : ℕ) (hm : 0 < n*p) (hΘ : 0 < Θ) (table : Fin n → Fin n → Fin n → ℚ) (one : Fin n → ℚ) (x : WrittenLattice n δ)
    (e : Fin r ≃ SST ((2*j) • ω δ g)) (f : Fin u ≃ SST (j • ω δ g))
    (s : ℚ) (q G : WrittenCovariance (n := n) (r := r)) (χ : Fin r → Fin n → ℚ)
    (ans : AllowedAnswers SamplingAndCoins) {S : WrittenImprovementSample n r}
    (out : (smoothImprovementDraw p Θ table one x e f s q G χ).Out ans (some S)) :
    WrittenImprovementPlaneInput (n*p) Θ (writtenImprovementPlaneQuery Θ S.2.2) := by
  classical
  unfold smoothImprovementDraw at out
  obtain ⟨y,_,last⟩ := Alg.out_bind.1 out
  let T := table
  let Z := writtenSharpLatticeBasis (writtenSharpLatticeRows T (primePowerSharpRows T)
    (tableWrittenWeylLattice T one x ((2*j) • ω δ g) e))
  let z := tableLatticeAnswer T Z y
  let v := (tableWrittenShear (n*p^2) T one q G χ).2.2
  let ρ := (Θ : ℚ)*periodQuadricRoot Θ s
  let H := tableWrittenWeylMetric T one x.2 (j • ω δ g) f
  have returned := (Alg.out_step.1 last).symm
  change smoothImprovementDrawOutput (n*p) ((Θ^11 : ℕ) : ℚ) T Z (rationalTableauFlagLift e f) (ρ • H) χ v y =
    some S at returned
  dsimp only [smoothImprovementDrawOutput] at returned
  split at returned
  · have same := Option.some.inj returned
    subst S
    refine ⟨rfl,rfl,?_⟩
    intro a
    have R : (1 : ℚ) ≤ ((Θ^11 : ℕ) : ℚ) := by exact_mod_cast Nat.succ_le_iff.2 (pow_pos hΘ 11)
    exact periodShearReduced_round hm R (periodDotProduct T z v) a
  · contradiction

theorem smoothImprovementTrial_asks {n r u δ g j D : ℕ} [Part3.Apps] [Pow2Rule]
    (p Θ : ℕ) (hm : 0 < n*p) (hΘ : 0 < Θ) (table : Fin n → Fin n → Fin n → ℚ) (one : Fin n → ℚ) (x : WrittenLattice n δ)
    (e : Fin r ≃ SST ((2*j) • ω δ g)) (f : Fin u ≃ SST (j • ω δ g))
    (a₀ s : ℚ) (q G : WrittenCovariance (n := n) (r := r)) (χ : Fin r → Fin n → ℚ)
    (X : WrittenImprovementState n r) (ans : AllowedAnswers (WrittenImprovementSig n))
    (draw : (smoothImprovementDraw p Θ table one x e f s q G χ).Asks (fun a => ans (.inl a)) (OnInstance D)) :
    (smoothImprovementTrial p Θ table one x e f a₀ s q G χ X).Asks ans (WrittenImprovementCalls (n*p) Θ D) := by
  unfold smoothImprovementTrial
  refine (Alg.Asks.inl draw).andThen fun S out => Alg.Asks.step_bind ?_
  have valid := smoothImprovementDraw_plane_input p Θ hm hΘ table one x e f s q G χ _ (Alg.out_inl.1 out)
  exact (Alg.Asks.ask valid).bind fun _ _ => Alg.Asks.step

variable {n r u δ g j p Θ D : ℕ} [NeZero p] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {E : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ E}
    {table : Fin n → Fin n → Fin n → ℚ} [IsTotallyReal E]
    [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]

set_option maxHeartbeats 1700000 in
theorem smoothImprovementComplete_asks (hz : IsPrimitiveRoot ζ p)
    (B : Basis (Fin n) ℤ (𝓞 E)) (hB : ∀ i, (B i : E) = θ i)
    (short : ∀ v : Place E, ∑ j, |v (θ j)| ≤ (n*p : ℝ))
    (hT : IsMultiplicationTable θ table) (one : Fin n → ℚ) (hOne : θ.equivFun.symm one = 1)
    (x : WrittenLattice n δ) (U : LatData E (Fin δ)) (hx : IsEncodingOf θ x U.lat)
    (v₀ : Place E) (hg : g ∈ Set.Ioo 0 δ) (hj : 2 ≤ j) (bound : r*n ≤ D)
    (e : Fin r ≃ SST ((2*j) • ω δ g)) (f : Fin u ≃ SST (j • ω δ g))
    (q G : WrittenCovariance (n := n) (r := r)) (χ : Fin r → Fin n → ℚ)
    {s a₀ : ℚ} (hs : 0 < s) (positive : 0 < Θ)
    (axisBudget : 2048*((n*p^2 : ℕ) : ℝ)*(finrank ℚ E : ℝ)^2 ≤ 9*(Θ : ℝ))
    (tailBudget : let C := calculus U hg j
      2^(2*C.t)*Real.log (80*(finrank ℚ E : ℝ)*C.nZ)*
        (128*((n*p^2 : ℕ) : ℝ)*(finrank ℚ E : ℝ)^2) ≤ Θ)
    (quadric : PeriodQuadricResult (calculus U hg j) Θ (periodQuadricLevel Θ s) (periodQuadricCenterScale Θ s)
      (fun i => θ.equivFun.symm (χ (e.symm i))) (decodeTableauForm θ e q) (decodeTableauForm θ e G))
    (attempts : ℕ) (ans : AllowedAnswers (WrittenImprovementSig n)) :
    (smoothImprovementComplete hg attempts p Θ table one x e f a₀ s q G χ).Asks ans
      (WrittenImprovementCalls (n*p) Θ D) := by
  have fromDraw := (smoothImprovementDraw_spec hz B hB short hT one hOne x U hx v₀ hg hj bound e f q G χ
    hs positive axisBudget tailBudget quadric (fun a => ans (.inl a))).1.asks
  have ok (X : WrittenImprovementState n r) :=
    smoothImprovementTrial_asks p Θ (Nat.mul_pos (by rw [← Fintype.card_fin n, ← finrank_eq_card_basis θ]; exact finrank_pos) (NeZero.pos p)) positive table one x e f a₀ s q G χ X
      ans fromDraw
  unfold smoothImprovementComplete smoothImprovementSearch periodBoundedRankDescent
  refine (Alg.Asks.loop_forall fun Y => ?_).andThen fun _ _ => Alg.Asks.step
  unfold periodBoundedRankBody
  have advance := (ok Y).andThen (k := fun o =>
    Alg.step [] (smoothImprovementAdvance (hg := hg) (n*p) Θ table e
      (tableWrittenWeylLattice table one x
        ((2*j) • ω δ g) e).2 s (periodQuadricMass Θ s) Y o)) fun _ _ => Alg.Asks.step
  exact (advance.tries (N := attempts)).bind fun _ _ => Alg.Asks.pure

end PrimeFiltration
