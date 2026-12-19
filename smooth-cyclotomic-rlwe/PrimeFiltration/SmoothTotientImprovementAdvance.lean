import PrimeFiltration.TableImprovementNormalize
import PrimeFiltration.TableImprovementEndpoint
import PrimeFiltration.SmoothTotientImprovementTrialCases
import PrimeFiltration.PeriodImprovementAdvance
import PrimeFiltration.PrimePowerImprovementAdvance

namespace PrimeFiltration

open QL QL.P01 QL.Shape QL.Square QL.Descent Matrix Module NumberField OneField
open scoped ENNReal

/-- Continue only at strictly smaller rank above one. At rank one, test
the cut and return its canonical row when the endpoint passes. -/
noncomputable def smoothImprovementAdvance {n r δ g j : ℕ}
    {hg : g ∈ Set.Ioo 0 δ} (m Θ : ℕ) (table : Fin n → Fin n → Fin n → ℚ)
    (e : Fin r ≃ SST ((2*j) • ω δ g))
    (T : WrittenCovariance (n := n) (r := r)) (s degree : ℚ) (X : WrittenImprovementState n r) :
    WrittenImprovementTrialResult n r → Option (WrittenImprovementState n r ⊕ WrittenImprovementResult n r)
  | .inl c =>
      some (.inr (.inl (tableImprovementNormalize m table T (s/(Θ : ℚ)^2) c)))
  | .inr Y =>
      if n < Module.finrank ℤ Y ∧ Module.finrank ℤ Y < Module.finrank ℤ X then some (.inl Y)
      else (tableImprovementEndpointTest (hg := hg) e
        table T Y degree).map (fun y => .inr (.inr y))

/-- The local trial followed by exact normalization or endpoint checking. -/
noncomputable def smoothImprovementAdvanceTrial {n r u δ g j : ℕ} [Part3.Apps] [Pow2Rule]
    {hg : g ∈ Set.Ioo 0 δ} (p Θ : ℕ) (table : Fin n → Fin n → Fin n → ℚ) (one : Fin n → ℚ) (x : WrittenLattice n δ)
    (e : Fin r ≃ SST ((2*j) • ω δ g)) (f : Fin u ≃ SST (j • ω δ g))
    (a₀ s degree : ℚ) (T q G : WrittenCovariance (n := n) (r := r)) (χ : Fin r → Fin n → ℚ)
    (X : WrittenImprovementState n r) :
    Alg (WrittenImprovementSig n) (Option (WrittenImprovementState n r ⊕ WrittenImprovementResult n r)) :=
  (smoothImprovementTrial p Θ table one x e f a₀ s q G χ X).andThen fun o =>
    Alg.step [] (smoothImprovementAdvance (hg := hg) (n*p) Θ table e T s degree X o)

/-- Bounded improvement search on the exact written cut state. -/
noncomputable def smoothImprovementSearch {n r u δ g j : ℕ} [Part3.Apps] [Pow2Rule]
    {hg : g ∈ Set.Ioo 0 δ} (attempts : ℕ) (p Θ : ℕ) (table : Fin n → Fin n → Fin n → ℚ) (one : Fin n → ℚ) (x : WrittenLattice n δ)
    (e : Fin r ≃ SST ((2*j) • ω δ g)) (f : Fin u ≃ SST (j • ω δ g))
    (a₀ s degree : ℚ) (T q G : WrittenCovariance (n := n) (r := r)) (χ : Fin r → Fin n → ℚ)
    (X : WrittenImprovementState n r) :
    Alg (WrittenImprovementSig n) (Option (WrittenImprovementResult n r)) :=
  periodBoundedRankDescent attempts (smoothImprovementAdvanceTrial (hg := hg) p Θ table one x e f a₀ s degree T q G χ)
    X

section
variable {n r u δ g j : ℕ} [Part3.Apps] [Pow2Rule]

/-- Each accepted continuation is obtained by applying the written
postprocessing to an accepted raw trial result. -/
theorem smoothImprovementAdvanceTrial_out {hg : g ∈ Set.Ioo 0 δ} (p Θ : ℕ)
    (table : Fin n → Fin n → Fin n → ℚ) (one : Fin n → ℚ) (x : WrittenLattice n δ)
    (e : Fin r ≃ SST ((2*j) • ω δ g)) (f : Fin u ≃ SST (j • ω δ g))
    (a₀ s degree : ℚ) (T q G : WrittenCovariance (n := n) (r := r)) (χ : Fin r → Fin n → ℚ)
    (X : WrittenImprovementState n r) (ans : AllowedAnswers (WrittenImprovementSig n))
    {y : WrittenImprovementState n r ⊕ WrittenImprovementResult n r}
    (out : (smoothImprovementAdvanceTrial (hg := hg) p Θ table one x e f a₀ s degree T q G χ X).Out ans (some y)) :
    ∃ a, (smoothImprovementTrial p Θ table one x e f a₀ s q G χ X).Out ans (some a) ∧
      smoothImprovementAdvance (hg := hg) (n*p) Θ table e T s degree X a = some y := by
  obtain ⟨a,ha,h⟩ := Alg.out_andThen.1 out
  exact ⟨a,ha,(Alg.out_step.1 h).symm⟩

theorem smoothImprovementAdvanceTrial_prob {hg : g ∈ Set.Ioo 0 δ} (p Θ : ℕ)
    (table : Fin n → Fin n → Fin n → ℚ) (one : Fin n → ℚ) (x : WrittenLattice n δ)
    (e : Fin r ≃ SST ((2*j) • ω δ g)) (f : Fin u ≃ SST (j • ω δ g))
    (a₀ s degree : ℚ) (T q G : WrittenCovariance (n := n) (r := r)) (χ : Fin r → Fin n → ℚ)
    (X : WrittenImprovementState n r) (laws : Laws (WrittenImprovementSig n))
    (Good : WrittenImprovementTrialResult n r → Prop) (ε : ℝ≥0∞)
    (draw : (smoothImprovementTrial p Θ table one x e f a₀ s q G χ X).prob laws
      (fun o => ∀ a ∈ o, ¬Good a) ≤ ε)
    (progress : ∀ a, (smoothImprovementTrial p Θ table one x e f a₀ s q G χ X).Out laws.ans (some a) →
      Good a → smoothImprovementAdvance (hg := hg) (n*p) Θ table e T s degree X a ≠ none) :
    (smoothImprovementAdvanceTrial (hg := hg) p Θ table one x e f a₀ s degree T q G χ X).prob laws
      (· = none) ≤ ε := by
  classical
  unfold smoothImprovementAdvanceTrial Alg.andThen
  refine (Alg.prob_bind_le (P := fun o => ∀ a ∈ o, ¬Good a) (r' := 0) draw ?_).trans_eq (add_zero _)
  rintro (_ | a) out good
  · exact (good (by simp)).elim
  · have ha : Good a := by simpa using good
    exact (Alg.prob_eq_zero (ans := laws.ans) (fun z hz none =>
      progress a out ha ((Alg.out_step.1 hz).symm.trans none))).le

end

variable {n r u δ g j p Θ : ℕ} {E : Type} [Field E] [NumberField E]
    {θ : Basis (Fin n) ℚ E} {table : Fin n → Fin n → Fin n → ℚ}

variable [Part3.Apps] [Pow2Rule]

set_option maxHeartbeats 1200000 in
theorem smoothImprovementTrial_cut_state (hT : IsMultiplicationTable θ table)
    (e : Fin r ≃ SST ((2*j) • ω δ g)) (f : Fin u ≃ SST (j • ω δ g))
    (one : Fin n → ℚ) (x : WrittenLattice n δ) (a₀ s : ℚ)
    (q G : WrittenCovariance (n := n) (r := r)) (χ : Fin r → Fin n → ℚ)
    (L : HermitianLattice E (SST ((2*j) • ω δ g)))
    (X : Submodule ℤ (Fin r → Fin n → ℚ))
    (J : Submodule E (SST ((2*j) • ω δ g) → E))
    (decode : X.map (periodReadTableau θ e) = (L.intersection J).restrictScalars ℤ)
    (ans : AllowedAnswers (WrittenImprovementSig n)) {Y : Submodule ℤ (Fin r → Fin n → ℚ)}
    (out : (smoothImprovementTrial p Θ table one x e f a₀ s q G χ X).Out ans (some (.inr Y))) :
    ∃ J', J' ≤ J ∧ Y.map (periodReadTableau θ e) = (L.intersection J').restrictScalars ℤ := by
  classical
  obtain ⟨S,_,reply,_,result⟩ := smoothImprovementTrial_out p Θ table one x e f
    a₀ s q G χ X ans out
  let w := writtenImprovementPlaneQuery Θ S.2.2
  unfold tableWrittenImprovementReply at result
  cases reply with
  | inl H =>
    change (if tablePlaneFormAccept table one a₀ w H then
      some (Sum.inl (writtenImprovementMajorant table Θ a₀ s q G χ S H)) else none) = some (Sum.inr Y) at result
    split at result
    · have eq : (Sum.inl (writtenImprovementMajorant table Θ a₀ s q G χ S H) :
          WrittenImprovementTrialResult n r) = Sum.inr Y := Option.some.inj result
      cases eq
    · contradiction
  | inr z =>
    change (if tablePlaneLineAccept table one w z then
      some (Sum.inr (writtenImprovementCut table X S.1 χ z)) else none) = some (Sum.inr Y) at result
    split at result
    · have eq := Option.some.inj result
      have cut := Sum.inr.inj eq
      subst Y
      exact ⟨_,inf_le_left,primePowerImprovementCut_intersection hT e L X J decode S.1 χ z⟩
    · contradiction

end PrimeFiltration
