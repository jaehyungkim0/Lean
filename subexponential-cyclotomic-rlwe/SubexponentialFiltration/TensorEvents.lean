import SubexponentialFiltration.ScalarEvents
import SubexponentialFiltration.BinaryStage
import SubexponentialFiltration.DescendingStage

namespace SubexponentialFiltration

open QL QL.P01 QL.Shape QL.Square QL.Descent PrimeFiltration OneField Matrix
open scoped ENNReal

def filteredEventBudget (l : ℕ) : ℕ := 1+l*(1+((l+2)*2+1))

theorem filteredRoundingLoop_events {α : Type} [DecidableEq α] {τ : α → Type} [Enc (∀ a, τ a)]
    (trial : (a : α) → (∀ b, τ b) → Alg SamplingAndCoins (Option (τ a)))
    (l : List α) (start : ∀ a, τ a)
    (h : ∀ a ∈ l, ∀ s, (trial a s).events (.on ⊤) ≤ 1) :
    (filteredRoundingLoop trial l start).events (.on ⊤) ≤ (filteredEventBudget l.length : ℝ≥0∞) := by
  unfold filteredRoundingLoop filteredEventBudget
  push_cast
  apply events_forEach
  intro a ha o
  cases o with
  | none => exact zero_le
  | some s =>
    unfold filteredRoundingRound
    have b := events_bind_step (f := fun o => o.map (fun u => Function.update s a u))
      (events_tries (l.length+2) (h a ha s))
    simpa only [Nat.cast_add,Nat.cast_ofNat,show (1:ℝ≥0∞)+1 = 2 by norm_num] using b

theorem smoothLatticeRounding_events {n r D k : ℕ} (p : ℕ)
    (T : Fin n → Fin n → Fin n → ℚ) (E : Fin D → Fin r → Fin n → ℚ)
    (a G : WrittenCovariance (n := n) (r := r)) (c : Fin r → Fin n → ℚ)
    (L : Fin k → Fin k → Fin r → ℚ) (cap : WrittenCovariance (n := n) (r := k)) :
    (smoothLatticeRoundingAlg p T E a G c L cap).events (.on ⊤) ≤ 1 := by
  unfold smoothLatticeRoundingAlg sample
  exact events_bind_step (Alg.events_ask _ _)

theorem smoothSquare_events [Part3.Apps] [Pow2Rule] {n δ r : ℕ}
    {ν : Shape δ} {s : Path ν ν → ℕ} (p : ℕ)
    (T : Fin n → Fin n → Fin n → ℚ) (one : Fin n → ℚ) (x : WrittenLattice n δ)
    (e : Fin r ≃ SST ν) (f : (a : Path ν ν) → Fin (s a) ≃ SST a.shape)
    (G : WrittenSquareMajorants n s) (scale : Path ν ν → ℚ) :
    (smoothSquare p T one x e f G scale).events (.on ⊤) ≤
      (filteredEventBudget (Fintype.card (Path ν ν)) : ℝ≥0∞) := by
  unfold smoothSquare
  refine (events_andThen (s := 0) (filteredRoundingLoop_events _ _ _ (fun a _ state => ?_))
    (fun _ => le_rfl)).trans_eq ?_
  · unfold smoothSquareTrial
    exact smoothLatticeRounding_events p T _ _ _ _ _ _
  · rw [add_zero,Finset.length_sort,Finset.card_univ]

theorem smoothTableauRoundingLoop_events {n δ g j r : ℕ}
    {hg : g ∈ Set.Ioo 0 δ} {s : AlphaEven hg (2*j) → ℕ} (p : ℕ)
    (T : Fin n → Fin n → Fin n → ℚ) (one : Fin n → ℚ) (x : WrittenLattice n δ)
    (e : Fin r ≃ SST ((2*j) • ω δ g))
    (f : (a : AlphaEven hg (2*j)) → Fin (s a) ≃ SST a.1.nu)
    (B : Finset (AlphaEven hg (2*j))) (X : WrittenCovariance (n := n) (r := r))
    (G : WrittenTableauMajorants n s) (ρ : AlphaEven hg (2*j) → ℚ) :
    (smoothTableauRoundingLoop p T one x e f B X G ρ).events (.on ⊤) ≤ (filteredEventBudget B.card : ℝ≥0∞) := by
  unfold smoothTableauRoundingLoop
  refine (filteredRoundingLoop_events _ _ _ (fun a _ state => ?_)).trans_eq ?_
  · unfold smoothTableauRoundingTrial
    exact smoothLatticeRounding_events p T _ _ _ _ _ _
  · rw [Finset.length_sort]

theorem independentAscentTrial_events {n r k D : ℕ} (m : ℕ)
    (R X A s b : ℚ) (T : Fin n → Fin n → Fin n → ℚ) (one : Fin n → ℚ)
    (Z : Fin D → Fin r → Fin n → ℚ) (L : Fin k → Fin k → Fin r → ℚ)
    (cap : WrittenCovariance (n := n) (r := k)) (q G : WrittenCovariance (n := n) (r := r))
    (χ : Fin r → Fin n → ℚ) :
    (independentAscentTrial m R X A s b T one Z L cap q G χ).events (.on ⊤) ≤ 2 := by
  have sampleBound : (independentShearDraw m R T one Z q G χ).events (.on ⊤) ≤ 1 := by
    unfold independentShearDraw sample
    exact events_bind_step (Alg.events_ask _ _)
  unfold independentAscentTrial
  rw [show (2 : ℝ≥0∞) = 1+1 by norm_num]
  refine events_andThen (events_bind_step ((events_inl _).le.trans sampleBound)) (fun _ => ?_)
  refine (events_bind (r := 0) le_rfl (fun _ => events_bind_step (Alg.events_ask _ _))).trans_eq (zero_add _)

theorem smoothTableauHistoryLoop_events {m n δ g j r u N : ℕ} [NeZero m]
    (b : ℚ) (D : Matrix (Fin N) (Fin n) ℚ) (T : Fin n → Fin n → Fin n → ℚ)
    (one : Fin n → ℚ) (x : WrittenLattice n δ) (hg : g ∈ Set.Ioo 0 δ)
    (e : Fin r ≃ SST ((2*j) • ω δ g)) (f : Fin u ≃ SST (j • ω δ g))
    (K₁ : WrittenCovariance (n := n) (r := r)) (rounds : ℕ) :
    (smoothTableauHistoryLoop m b D T one x hg e f K₁ rounds).events (.on ⊤) ≤
      (scalarChainEvents rounds : ℝ≥0∞) := by
  unfold smoothTableauHistoryLoop
  have upper (state : Option (WrittenCovarianceHistory n r)) :
      (smoothTableauHistoryRound m b D T one x hg e f K₁ (rounds+1) state).events (.on ⊤) ≤
        ((rounds : ℝ≥0∞)+1)*2+1 := by
    cases state with
    | none => exact zero_le
    | some hs =>
      unfold smoothTableauHistoryRound
      refine (events_bind_step (events_tries (rounds+1) (r := 1) ?_)).trans_eq ?_
      · unfold smoothTableauCoinTrial smoothSketchCoinTrial coins
        exact events_bind_step (Alg.events_ask _ _)
      · simp only [Nat.cast_add,Nat.cast_one,show (1:ℝ≥0∞)+1 = 2 by norm_num]
  simpa only [List.length_range,scalarChainEvents,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat] using
    events_forEach (l := List.range rounds) (state := some []) (fun _ _ s => upper s)

theorem smoothTableauTerminal_events {n δ g j r : ℕ}
    {hg : g ∈ Set.Ioo 0 δ} {s : AlphaEven hg (2*j) → ℕ} (p batch : ℕ)
    (T : Fin n → Fin n → Fin n → ℚ) (one : Fin n → ℚ) (x : WrittenLattice n δ)
    (e : Fin r ≃ SST ((2*j) • ω δ g))
    (f : (a : AlphaEven hg (2*j)) → Fin (s a) ≃ SST a.1.nu)
    (lam₀ : ℚ) (F Ψ K : WrittenCovariance (n := n) (r := r))
    (history : List (WrittenCovariance (n := n) (r := r)))
    (major : WrittenTableauMajorants n s) (ρ : AlphaEven hg (2*j) → ℚ) :
    (smoothTableauTerminalAlg p batch T one x e f lam₀ F Ψ K history major ρ).events (.on ⊤) ≤
      (filteredEventBudget (writtenTableauHighSet hg j).card : ℝ≥0∞) := by
  unfold smoothTableauTerminalAlg
  apply events_bind_step
  exact smoothTableauRoundingLoop_events p T one x e f _ _ major ρ

def lowRankEventBudget (r δ c : ℕ) : ℕ :=
  3*(scalarChainEvents (tableauRoundCount r (cLow δ))+filteredEventBudget c+1)+1

theorem smoothTableauLowRank_events {p n δ g j r u N : ℕ} [NeZero p]
    {hg : g ∈ Set.Ioo 0 δ} {s : AlphaEven hg (2*j) → ℕ}
    (D₀ : Matrix (Fin N) (Fin n) ℚ) (T : Fin n → Fin n → Fin n → ℚ)
    (one : Fin n → ℚ) (x : WrittenLattice n δ)
    (e : Fin r ≃ SST ((2*j) • ω δ g)) (half : Fin u ≃ SST (j • ω δ g))
    (f : (a : AlphaEven hg (2*j)) → Fin (s a) ≃ SST a.1.nu)
    (lam : ℚ) (F Ψ K : WrittenCovariance (n := n) (r := r))
    (major : WrittenTableauMajorants n s) (ρ : AlphaEven hg (2*j) → ℚ) :
    (smoothTableauLowRank p D₀ T one x e half f lam F Ψ K major ρ).events (.on ⊤) ≤
      (lowRankEventBudget r δ (writtenTableauHighSet hg j).card : ℝ≥0∞) := by
  unfold smoothTableauLowRank smoothTableauLowRankTrial lowRankEventBudget
  push_cast
  refine events_tries 3 (events_andThen (smoothTableauHistoryLoop_events _ D₀ T one x hg e half _ _) ?_)
  intro history
  exact smoothTableauTerminal_events p _ T one x e f _ _ _ _ history major ρ

def quadricEventBudget (r δ low high : ℕ) : ℕ :=
  7+ (filteredEventBudget low+(3*(lowRankEventBudget r δ high+1)+1))

theorem independentQuadric_events [Part3.Apps] [Pow2Rule] {p n δ g j r u N : ℕ}
    [NeZero p] {hg : g ∈ Set.Ioo 0 δ} {s : AlphaEven hg (2*j) → ℕ}
    (D₀ : Matrix (Fin N) (Fin n) ℚ) (T : Fin n → Fin n → Fin n → ℚ)
    (one : Fin n → ℚ) (x : WrittenLattice n δ)
    (e : Fin r ≃ SST ((2*j) • ω δ g)) (half : Fin u ≃ SST (j • ω δ g))
    (f : (a : AlphaEven hg (2*j)) → Fin (s a) ≃ SST a.1.nu)
    (a G : WrittenCovariance (n := n) (r := r)) (I lam : ℚ)
    (major : WrittenTableauMajorants n s) (scale : AlphaEven hg (2*j) → ℚ) :
    (independentQuadric p D₀ T one x e half f a G I lam major scale).events (.on ⊤) ≤
      (quadricEventBudget r δ (writtenQuadricLowSet hg j).card (writtenTableauHighSet hg j).card : ℝ≥0∞) := by
  unfold independentQuadric quadricEventBudget
  push_cast
  have flagBound : (smoothQuadricFlagFunctional p T one x e half I a G).events (.on ⊤) ≤ 1 := by
    unfold smoothQuadricFlagFunctional
    exact smoothLatticeRounding_events p T _ _ _ _ _ _
  have flag := (events_tries 3 flagBound).trans_eq (show (3 : ℝ≥0∞)*(1+1)+1 = 7 by norm_num)
  refine events_andThen flag (fun χ => ?_)
  refine events_andThen (smoothTableauRoundingLoop_events p T one x e f _ _ major _) (fun _ => ?_)
  exact events_bind_step (events_tries 3 (smoothTableauLowRank_events D₀ T one x e half f _ _ _ _ major _))

end SubexponentialFiltration
