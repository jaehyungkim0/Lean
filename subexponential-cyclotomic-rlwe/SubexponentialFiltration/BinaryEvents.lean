import SubexponentialFiltration.TensorEvents
import SubexponentialFiltration.WeakPlaneRecursion

namespace SubexponentialFiltration

open QL QL.P01 QL.Shape QL.Square QL.Descent PrimeFiltration OneField Matrix
open scoped ENNReal

noncomputable def ascendOnceEvents (j : ℕ) : ℕ :=
  quadricEventBudget (writtenShapeRank ((2*j) • ω 2 1)) 2
    (writtenQuadricLowSet binaryInterior j).card (writtenTableauHighSet binaryInterior j).card+2

noncomputable def descendOnceEvents (j : ℕ) : ℕ :=
  filteredEventBudget (Fintype.card (Path (j • ω 2 1) (j • ω 2 1)))

theorem binaryAscent_events [Part3.Apps] [Pow2Rule] {n N : ℕ}
    (m j : ℕ) [NeZero m] (D₀ : Matrix (Fin N) (Fin n) ℚ)
    (T : Fin n → Fin n → Fin n → ℚ) (one : Fin n → ℚ) (x : WrittenLattice n 2)
    (row : BinaryRowMajorants n) (det : BinaryDetMajorants n)
    (I lam Θ R X A ρ b : ℚ) :
    (binaryAscent m j D₀ T one x row det I lam Θ R X A ρ b).events (.on ⊤) ≤
      (ascendOnceEvents j : ℝ≥0∞) := by
  unfold binaryAscent ascendOnceEvents
  push_cast
  refine events_andThen ?_ fun _ => independentAscentTrial_events m R X A _ b T one _ _ _ _ _ _
  rw [events_inl]
  exact independentQuadric_events D₀ T one x _ _ _ _ _ I lam _ _

theorem binaryDescent_events [Part3.Apps] [Pow2Rule] {n : ℕ}
    (m j : ℕ) (T : Fin n → Fin n → Fin n → ℚ) (one : Fin n → ℚ) (x : WrittenLattice n 2)
    (row : BinaryRowMajorants n) (det : BinaryDetMajorants n) :
    (binaryDescent m j T one x row det).events (.on ⊤) ≤ (descendOnceEvents j : ℝ≥0∞) :=
  smoothSquare_events m T one x _ _ _ _

noncomputable def passEventBudget (J attempts : ℕ) (cost : ℕ → ℕ) : ℕ :=
  1+(J-1)*(1+(attempts*((∑ j ∈ Finset.range (J+1), cost j)+1)+1))

theorem passEventAllowance {J j : ℕ} (cost : ℕ → ℕ) (hj : j ≤ J) :
    (cost j : ℝ≥0∞) ≤ ((∑ j ∈ Finset.range (J+1), cost j : ℕ) : ℝ≥0∞) := by
  exact_mod_cast (Finset.single_le_sum (f := cost) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega : j < J+1)))

theorem ascendingTable_events [Part3.Apps] [Pow2Rule] {n N : ℕ}
    (m J A P attempts : ℕ) [NeZero m] (Θ : ℕ → ℕ)
    (D₀ : Matrix (Fin N) (Fin n) ℚ) (T : Fin n → Fin n → Fin n → ℚ) (one : Fin n → ℚ)
    (x : WrittenLattice n 2) (X Xinner : ℚ) (r : ℕ → ℚ)
    (initial : BinaryRows n) (det : BinaryDetMajorants n) :
    (ascendingTable m J A P attempts Θ D₀ T one x X Xinner r initial det).events (.on ⊤) ≤
      (passEventBudget J attempts ascendOnceEvents : ℝ≥0∞) := by
  unfold ascendingTable passEventBudget
  have bound j (mem : j ∈ List.range' 2 (J-1)) (rows : BinaryRows n) :
      (binaryStage m j A P (Θ j) D₀ T one x X Xinner (binarySchedule A r) (binaryRowRead rows) det).events
        (.on ⊤) ≤ ((∑ j ∈ Finset.range (J+1), ascendOnceEvents j : ℕ) : ℝ≥0∞) := by
    have hm := List.mem_range'.mp mem
    unfold binaryStage binaryNormalizeAttempt
    exact events_bind_step ((binaryAscent_events m j D₀ T one x (binaryRowRead rows) det _ _ _ _ _ _ _ _).trans
      (passEventAllowance _ (by omega)))
  simpa only [List.length_range',Nat.cast_add,Nat.cast_mul,Nat.cast_one] using
    binaryPass_events _ _ _ attempts initial _ bound

theorem descendingTable_events [Part3.Apps] [Pow2Rule] {n : ℕ}
    (m J P c attempts : ℕ) (T : Fin n → Fin n → Fin n → ℚ) (one : Fin n → ℚ)
    (x : WrittenLattice n 2) (Z : ℚ) (initial : BinaryRows n) (det : BinaryDetMajorants n) :
    (descendingTable m J P c attempts T one x Z initial det).events (.on ⊤) ≤
      (passEventBudget J attempts descendOnceEvents : ℝ≥0∞) := by
  unfold descendingTable passEventBudget
  have bound j (mem : j ∈ (List.range' 2 (J-1)).reverse) (rows : BinaryRows n) :
      (descendingStage m j P c T one x Z (binaryRowRead rows) det).events (.on ⊤) ≤
        ((∑ j ∈ Finset.range (J+1), descendOnceEvents j : ℕ) : ℝ≥0∞) := by
    have hm := List.mem_range'.mp (List.mem_reverse.mp mem)
    unfold descendingStage binaryNormalizeAttempt
    exact events_bind_step ((binaryDescent_events m j T one x (binaryRowRead rows) det).trans
      (passEventAllowance _ (by omega)))
  simpa only [List.length_reverse,List.length_range',Nat.cast_add,Nat.cast_mul,Nat.cast_one] using
    binaryPass_events (List.range' 2 (J-1)).reverse id _ attempts initial
      (fun k rows => descendingStage m k P c T one x Z (binaryRowRead rows) det) bound

noncomputable def improveEventBudget (n m J attempts : ℕ) : ℕ :=
  detTableEvents n m (2*J) attempts+(passEventBudget J attempts ascendOnceEvents+
    (passEventBudget J attempts descendOnceEvents+(attempts*(descendOnceEvents 1+1)+1)))

theorem binaryImprove_events [Part3.Apps] [Pow2Rule] {n N : ℕ}
    (m J A R c attempts : ℕ) [NeZero m] (D₀ : Matrix (Fin N) (Fin (n+1)) ℚ)
    (T : Fin (n+1) → Fin (n+1) → Fin (n+1) → ℚ) (one : Fin (n+1) → ℚ)
    (x : WrittenLattice (n+1) 2) (X : ℚ) (seed : StoredRow (n+1) 1) :
    (binaryImprove m J A R c attempts D₀ T one x X seed).events (.on ⊤) ≤
      (improveEventBudget (n+1) m J attempts : ℝ≥0∞) := by
  unfold binaryImprove improveEventBudget
  push_cast
  refine events_andThen ((events_inl _).le.trans (binaryDetTable_events m (2*J) attempts T one x)) (fun w => ?_)
  refine events_andThen (ascendingTable_events m J A _ attempts _ D₀ T one x X _ _ _ _) (fun rows => ?_)
  rw [events_inl]
  unfold completeBinaryDescent
  refine events_andThen (descendingTable_events m J _ c attempts T one x _ rows _) (fun out => ?_)
  unfold binaryEnding
  exact events_tries attempts (events_bind_step (binaryDescent_events m 1 T one x _ _))

theorem liftShearCall_events {n : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (one : Fin n → ℚ) (q : (WrittenImprovementSig n).Query) :
    (liftShearCall T one q).events (.on ⊤) ≤ 1 := by
  cases q with
  | inl q => exact Alg.events_ask _ _
  | inr w => exact events_bind_step (Alg.events_ask _ _)

noncomputable def planeBodyEvents (n m J : ℕ) : ℕ :=
  let attempts := binaryAttempts J
  2*((attempts*2+1+2*improveEventBudget n m J attempts)+1)+1

theorem weakPlaneBody_events [Part3.Apps] [Pow2Rule] {n N : ℕ}
    (m J R : ℕ) [NeZero m] (A : ℕ → ℕ) (D₀ : Matrix (Fin N) (Fin (n+1)) ℚ)
    (T : Fin (n+1) → Fin (n+1) → Fin (n+1) → ℚ) (one : Fin (n+1) → ℚ)
    (j : ℕ) (q : GeneralPlaneRequest (n+1)) :
    (weakPlaneBody m J R A D₀ T one j q).events (.on ⊤) ≤ (planeBodyEvents (n+1) m J : ℝ≥0∞) := by
  unfold weakPlaneBody planeBodyEvents
  push_cast
  apply events_tries
  unfold weakPlaneStage
  refine events_andThen ?_ fun H => ?_
  · have ask : ((Alg.ask (S := PlaneBodySig (n+1)) (.inr q)).bind
        (guardGeneralForm T q.1 (A j : ℚ) q.2)).events (.on ⊤) ≤ 1 := by
      unfold guardGeneralForm
      exact events_bind_step (Alg.events_ask _ _)
    exact (events_tries (binaryAttempts J) ask).trans_eq (by rw [show (1:ℝ≥0∞)+1 = 2 by norm_num])
  · unfold guardGeneralForm
    apply events_bind_step
    let raw := binaryImprove m J (A j) R 18 (binaryAttempts J) D₀ T one q.1 q.2
      (writtenPlaneSeed q.1 H (2*(A j : ℚ)*q.2))
    have sb := Alg.events_subst_le (t := raw) (h := liftShearCall T one) (r := 1)
      (ans := ⊤) (ans' := ⊤) (fun _ _ _ _ => trivial)
      (fun w _ => liftShearCall_events T one w)
    exact sb.trans (by
      rw [show (1:ℝ≥0∞)+1 = 2 by norm_num]
      exact mul_le_mul' le_rfl (binaryImprove_events m J (A j) R 18 (binaryAttempts J) D₀ T one q.1 q.2 _))

end SubexponentialFiltration
