import SubexponentialFiltration.ScheduledValue
import SubexponentialFiltration.DyadicBudget

namespace SubexponentialFiltration

open QL QL.P01 PrimeFiltration Matrix
open scoped ENNReal

def valueAscentEvents (n m J : ℕ) : ℕ :=
  detTableEvents n m (2*J) (binaryAttempts J) +
    (1+J*(1+(binaryAttempts J*((J+1)*ascendEventsMajor J+1)+1)))

theorem valueAscent_events [Part3.Apps] [Pow2Rule] {n N : ℕ}
    (m J A j₀ : ℕ) [NeZero m] (D₀ : Matrix (Fin N) (Fin (n+1)) ℚ)
    (T : Fin (n+1) → Fin (n+1) → Fin (n+1) → ℚ) (one : Fin (n+1) → ℚ)
    (x : WrittenLattice (n+1) 2) (X : ℚ) (seed : StoredRow (n+1) 1) :
    (valueAscent m J A j₀ D₀ T one x X seed).events (.on ⊤) ≤ (valueAscentEvents (n+1) m J : ℝ≥0∞) := by
  unfold valueAscent valueAscentEvents
  push_cast only [Nat.cast_add]
  refine events_andThen ((events_inl _).le.trans (binaryDetTable_events m (2*J) (binaryAttempts J) T one x)) fun _ => ?_
  refine (ascendingTable_events m J A _ _ _ D₀ T one x X _ _ _ _).trans ?_
  exact_mod_cast passEventBudget_le (J := J) (attempts := binaryAttempts J)
    (fun _ h => ascendOnceEvents_le h)

def valueProbeEvents (n m J : ℕ) : ℕ := 5+2*valueAscentEvents n m J

theorem valueProbeBody_events [Part3.Apps] [Pow2Rule] {n N : ℕ}
    (m J A j₀ : ℕ) [NeZero m] (D₀ : Matrix (Fin N) (Fin (n+1)) ℚ)
    (T : Fin (n+1) → Fin (n+1) → Fin (n+1) → ℚ) (one : Fin (n+1) → ℚ)
    (x : WrittenLattice (n+1) 2) (X : ℚ) :
    (valueProbeBody m J A j₀ D₀ T one x X).events (.on ⊤) ≤ (valueProbeEvents (n+1) m J : ℝ≥0∞) := by
  unfold valueProbeBody valueProbeEvents
  push_cast
  have ask : ((Alg.ask (S := PlaneBodySig (n+1)) (.inr (x,X))).bind
      (guardGeneralForm T x (A : ℚ) X)).events (.on ⊤) ≤ 1 := by
    unfold guardGeneralForm
    exact events_bind_step (Alg.events_ask _ _)
  have attempts := (events_tries 2 ask).trans_eq (by norm_num : (2:ℝ≥0∞)*(1+1)+1 = 5)
  refine events_andThen attempts fun H => ?_
  let raw := readValueTensor J (valueAscent m J A j₀ D₀ T one x X (writtenPlaneSeed x H (2*(A : ℚ)*X)))
  have bound := Alg.events_subst_le (t := raw) (h := liftShearCall T one) (r := 1) (ans := ⊤) (ans' := ⊤)
    (fun _ _ _ _ => trivial) (fun w _ => liftShearCall_events T one w)
  refine bound.trans ?_
  rw [show (1:ℝ≥0∞)+1 = 2 by norm_num]
  exact mul_le_mul' le_rfl (events_bind_step (valueAscent_events m J A j₀ D₀ T one x X _))

theorem closedValueProbe_events [Part3.Apps] [Pow2Rule] {n N : ℕ}
    (m J A j₀ : ℕ) [NeZero m] (D₀ : Matrix (Fin N) (Fin (n+1)) ℚ)
    (T : Fin (n+1) → Fin (n+1) → Fin (n+1) → ℚ) (one : Fin (n+1) → ℚ)
    (x : WrittenLattice (n+1) 2) (X : ℚ)
    (call : GeneralPlaneRequest (n+1) → Alg SamplingAndCoins (Option (WrittenPlaneForm (n+1))))
    {E : ℕ} (hE : ∀ w, (call w).events (.on ⊤) ≤ (E : ℝ≥0∞)) :
    (closedValueProbe m J A j₀ D₀ T one x X call).events (.on ⊤) ≤
      (((E+2)*valueProbeEvents (n+1) m J : ℕ) : ℝ≥0∞) := by
  unfold closedValueProbe closePlaneBody
  push_cast
  refine (Alg.events_subst_le (r := (E : ℝ≥0∞)+1) (ans := ⊤) (ans' := ⊤)
    (fun _ _ _ _ => trivial) ?_).trans ?_
  · intro z _
    cases z with
    | inl q => exact (Alg.events_ask _ _).trans le_add_self
    | inr q => exact (hE q).trans le_self_add
  rw [add_assoc,show (1:ℝ≥0∞)+1 = 2 by norm_num]
  exact mul_le_mul' le_rfl (valueProbeBody_events m J A j₀ D₀ T one x X)

theorem planeValueGrid_events {S : Interface} {α : Type} (n J : ℕ)
    (trial : ℚ → Alg S (Option α)) {E : ℝ≥0∞} (hE : ∀ X, (trial X).events (.on ⊤) ≤ E) :
    (planeValueGrid n J trial).events (.on ⊤) ≤ 1+(J+1:ℝ≥0∞)*(1+E) := by
  have bound : (planeValueGrid n J trial).events (.on ⊤) ≤ 1+((List.range (J+1)).length:ℝ≥0∞)*(1+E) := by
    unfold planeValueGrid Alg.firstSome
    refine (events_bind (s := 0) (events_forEachUntil (r := E) ?_) ?_).trans_eq (add_zero _)
    · intro j _ _
      refine (events_bind (s := 0) (events_bind_step (hE (valueGrid n j))) ?_).trans_eq (add_zero E)
      intro o
      exact le_rfl
    · intro o
      exact le_rfl
  simpa only [List.length_range,Nat.cast_add,Nat.cast_one] using bound

noncomputable def scheduledValueEvents {n : ℕ} (N m k H : ℕ) : ℕ :=
  1+(H+1)*(1+(scheduledPlaneEvents N n m k+2)*valueProbeEvents n m (valueLastIndex N valueDegreeExponent))

theorem scheduledValue_events [Part3.Apps] [Pow2Rule] {n N₀ : ℕ}
    (N m k : ℕ) [NeZero m] (D₀ : Matrix (Fin N₀) (Fin (n+1)) ℚ)
    (T : Fin (n+1) → Fin (n+1) → Fin (n+1) → ℚ) (one : Fin (n+1) → ℚ)
    (x : WrittenLattice (n+1) 2) :
    (scheduledValue N m k D₀ T one x).events (.on ⊤) ≤
      (scheduledValueEvents (n := n+1) N m k (valueHorizon T x) : ℝ≥0∞) := by
  unfold scheduledValue scheduledValueEvents
  push_cast only [Nat.cast_add,Nat.cast_one,Nat.cast_mul]
  apply planeValueGrid_events
  intro X
  exact (closedValueProbe_events m _ _ _ D₀ T one x X _ (scheduledPlane_events N m k D₀ T one)).trans_eq
    (by push_cast; rfl)

end SubexponentialFiltration
