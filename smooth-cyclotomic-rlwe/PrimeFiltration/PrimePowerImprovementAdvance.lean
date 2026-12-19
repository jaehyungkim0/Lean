import PrimeFiltration.PrimePowerImprovementNormalize
import PrimeFiltration.PrimePowerImprovementEndpoint
import PrimeFiltration.PrimePowerImprovementTrialCases
import PrimeFiltration.PeriodImprovementAdvance

namespace PrimeFiltration

open QL QL.P01 QL.Shape QL.Square QL.Descent Matrix Module NumberField OneField
open scoped ENNReal

/-- Continue only at strictly smaller rank above one. At rank one, test
the cut and return its canonical row when the endpoint passes. -/
noncomputable def primePowerImprovementAdvance {n r δ g j : ℕ}
    {hg : g ∈ Set.Ioo 0 δ} (m Θ : ℕ) (table : Fin n → Fin n → Fin n → ℚ)
    (e : Fin r ≃ SST ((2*j) • ω δ g))
    (T : WrittenCovariance (n := n) (r := r)) (s degree : ℚ) (X : WrittenImprovementState n r) :
    WrittenImprovementTrialResult n r → Option (WrittenImprovementState n r ⊕ WrittenImprovementResult n r)
  | .inl c =>
      some (.inr (.inl (primePowerImprovementNormalize m table T (s/(Θ : ℚ)^2) c)))
  | .inr Y =>
      if n < Module.finrank ℤ Y ∧ Module.finrank ℤ Y < Module.finrank ℤ X then some (.inl Y)
      else (primePowerImprovementEndpointTest (hg := hg) e
        table T Y degree).map (fun y => .inr (.inr y))

/-- The local trial followed by exact normalization or endpoint checking. -/
noncomputable def primePowerImprovementAdvanceTrial {n r u δ g j : ℕ} [Part3.Apps] [Pow2Rule]
    {hg : g ∈ Set.Ioo 0 δ} (p m Θ : ℕ) (table : Fin n → Fin n → Fin n → ℚ) (x : WrittenLattice n δ)
    (e : Fin r ≃ SST ((2*j) • ω δ g)) (f : Fin u ≃ SST (j • ω δ g))
    (a₀ s degree : ℚ) (T q G : WrittenCovariance (n := n) (r := r)) (χ : Fin r → Fin n → ℚ)
    (X : WrittenImprovementState n r) :
    Alg (WrittenImprovementSig n) (Option (WrittenImprovementState n r ⊕ WrittenImprovementResult n r)) :=
  (primePowerImprovementTrial p m Θ table x e f a₀ s q G χ X).andThen fun o =>
    Alg.step [] (primePowerImprovementAdvance (hg := hg) m Θ table e T s degree X o)

/-- Bounded improvement search on the exact written cut state. -/
noncomputable def primePowerImprovementSearch {n r u δ g j : ℕ} [Part3.Apps] [Pow2Rule]
    {hg : g ∈ Set.Ioo 0 δ} (attempts : ℕ) (p m Θ : ℕ) (table : Fin n → Fin n → Fin n → ℚ) (x : WrittenLattice n δ)
    (e : Fin r ≃ SST ((2*j) • ω δ g)) (f : Fin u ≃ SST (j • ω δ g))
    (a₀ s degree : ℚ) (T q G : WrittenCovariance (n := n) (r := r)) (χ : Fin r → Fin n → ℚ)
    (X : WrittenImprovementState n r) :
    Alg (WrittenImprovementSig n) (Option (WrittenImprovementResult n r)) :=
  periodBoundedRankDescent attempts (primePowerImprovementAdvanceTrial (hg := hg) p m Θ table x e f a₀ s degree T q G χ)
    X

section
variable {n r u δ g j : ℕ} [Part3.Apps] [Pow2Rule]

/-- Each accepted continuation is obtained by applying the written
postprocessing to an accepted raw trial result. -/
theorem primePowerImprovementAdvanceTrial_out {hg : g ∈ Set.Ioo 0 δ} (p m Θ : ℕ)
    (table : Fin n → Fin n → Fin n → ℚ) (x : WrittenLattice n δ)
    (e : Fin r ≃ SST ((2*j) • ω δ g)) (f : Fin u ≃ SST (j • ω δ g))
    (a₀ s degree : ℚ) (T q G : WrittenCovariance (n := n) (r := r)) (χ : Fin r → Fin n → ℚ)
    (X : WrittenImprovementState n r) (ans : AllowedAnswers (WrittenImprovementSig n))
    {y : WrittenImprovementState n r ⊕ WrittenImprovementResult n r}
    (out : (primePowerImprovementAdvanceTrial (hg := hg) p m Θ table x e f a₀ s degree T q G χ X).Out ans (some y)) :
    ∃ a, (primePowerImprovementTrial p m Θ table x e f a₀ s q G χ X).Out ans (some a) ∧
      primePowerImprovementAdvance (hg := hg) m Θ table e T s degree X a = some y := by
  obtain ⟨a,ha,h⟩ := Alg.out_andThen.1 out
  exact ⟨a,ha,(Alg.out_step.1 h).symm⟩

theorem primePowerImprovementAdvanceTrial_prob {hg : g ∈ Set.Ioo 0 δ} (p m Θ : ℕ)
    (table : Fin n → Fin n → Fin n → ℚ) (x : WrittenLattice n δ)
    (e : Fin r ≃ SST ((2*j) • ω δ g)) (f : Fin u ≃ SST (j • ω δ g))
    (a₀ s degree : ℚ) (T q G : WrittenCovariance (n := n) (r := r)) (χ : Fin r → Fin n → ℚ)
    (X : WrittenImprovementState n r) (laws : Laws (WrittenImprovementSig n))
    (Good : WrittenImprovementTrialResult n r → Prop) (ε : ℝ≥0∞)
    (draw : (primePowerImprovementTrial p m Θ table x e f a₀ s q G χ X).prob laws
      (fun o => ∀ a ∈ o, ¬Good a) ≤ ε)
    (progress : ∀ a, (primePowerImprovementTrial p m Θ table x e f a₀ s q G χ X).Out laws.ans (some a) →
      Good a → primePowerImprovementAdvance (hg := hg) m Θ table e T s degree X a ≠ none) :
    (primePowerImprovementAdvanceTrial (hg := hg) p m Θ table x e f a₀ s degree T q G χ X).prob laws
      (· = none) ≤ ε := by
  classical
  unfold primePowerImprovementAdvanceTrial Alg.andThen
  refine (Alg.prob_bind_le (P := fun o => ∀ a ∈ o, ¬Good a) (r' := 0) draw ?_).trans_eq (add_zero _)
  rintro (_ | a) out good
  · exact (good (by simp)).elim
  · have ha : Good a := by simpa using good
    exact (Alg.prob_eq_zero (ans := laws.ans) (fun z hz none =>
      progress a out ha ((Alg.out_step.1 hz).symm.trans none))).le

end

variable {n r u δ g j p m Θ : ℕ} {E : Type} [Field E] [NumberField E]
    {θ : Basis (Fin n) ℚ E} {table : Fin n → Fin n → Fin n → ℚ}

/-- The written cut of an exactly saturated state remains the full
intersection with a field subspace. -/
theorem primePowerImprovementCut_intersection (hT : IsMultiplicationTable θ table)
    {I : Type} [Fintype I] (e : Fin r ≃ I) (L : HermitianLattice E I)
    (X : Submodule ℤ (Fin r → Fin n → ℚ)) (J : Submodule E (I → E))
    (decode : X.map (periodReadTableau θ e) = (L.intersection J).restrictScalars ℤ)
    (ξ χ : Fin r → Fin n → ℚ) (z : Fin n → ℚ) :
    let read := periodReadTableau θ e
    let W := LinearMap.ker (dotProductBilin E E (read ξ - θ.equivFun.symm z • read χ))
    (writtenImprovementCut table X ξ χ z).map read = (L.intersection (J ⊓ W)).restrictScalars ℤ := by
  intro read W
  have eq := primePowerImprovementCut_map hT e X ξ χ z
  change (writtenImprovementCut table X ξ χ z).map read = X.map read ⊓ W.restrictScalars ℤ at eq
  rw [eq, decode]
  ext x
  change (x ∈ L.carrierModule ∧ x ∈ J) ∧ x ∈ W ↔ x ∈ L.carrierModule ∧ x ∈ J ∧ x ∈ W
  exact and_assoc

variable [Part3.Apps] [Pow2Rule]

set_option maxHeartbeats 1200000 in
theorem primePowerImprovementTrial_cut_state (hT : IsMultiplicationTable θ table)
    (e : Fin r ≃ SST ((2*j) • ω δ g)) (f : Fin u ≃ SST (j • ω δ g))
    (x : WrittenLattice n δ) (a₀ s : ℚ)
    (q G : WrittenCovariance (n := n) (r := r)) (χ : Fin r → Fin n → ℚ)
    (L : HermitianLattice E (SST ((2*j) • ω δ g)))
    (X : Submodule ℤ (Fin r → Fin n → ℚ))
    (J : Submodule E (SST ((2*j) • ω δ g) → E))
    (decode : X.map (periodReadTableau θ e) = (L.intersection J).restrictScalars ℤ)
    (ans : AllowedAnswers (WrittenImprovementSig n)) {Y : Submodule ℤ (Fin r → Fin n → ℚ)}
    (out : (primePowerImprovementTrial p m Θ table x e f a₀ s q G χ X).Out ans (some (.inr Y))) :
    ∃ J', J' ≤ J ∧ Y.map (periodReadTableau θ e) = (L.intersection J').restrictScalars ℤ := by
  classical
  obtain ⟨S,_,reply,_,result⟩ := primePowerImprovementTrial_out p m Θ table x e f
    a₀ s q G χ X ans out
  let w := writtenImprovementPlaneQuery Θ S.2.2
  unfold primePowerWrittenImprovementReply at result
  cases reply with
  | inl H =>
    change (if primePowerPlaneFormAccept table a₀ w H then
      some (Sum.inl (writtenImprovementMajorant table Θ a₀ s q G χ S H)) else none) = some (Sum.inr Y) at result
    split at result
    · have eq : (Sum.inl (writtenImprovementMajorant table Θ a₀ s q G χ S H) :
          WrittenImprovementTrialResult n r) = Sum.inr Y := Option.some.inj result
      cases eq
    · contradiction
  | inr z =>
    change (if primePowerPlaneLineAccept table w z then
      some (Sum.inr (writtenImprovementCut table X S.1 χ z)) else none) = some (Sum.inr Y) at result
    split at result
    · have eq := Option.some.inj result
      have cut := Sum.inr.inj eq
      subst Y
      exact ⟨_,inf_le_left,primePowerImprovementCut_intersection hT e L X J decode S.1 χ z⟩
    · contradiction

end PrimeFiltration
