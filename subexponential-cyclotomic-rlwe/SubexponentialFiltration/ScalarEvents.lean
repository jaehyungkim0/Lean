import SubexponentialFiltration.EventBudget
import SubexponentialFiltration.BinaryDeterminant
import SubexponentialFiltration.SplitProductRound

namespace SubexponentialFiltration

open QL QL.P01 PrimeFiltration OneField RankOne Matrix
open scoped ENNReal

def scalarChainEvents (J : ℕ) : ℕ := 1+J*(1+((J+1)*2+1))

theorem smoothRankOneChain_events {n : ℕ} (p : ℕ) (T : Fin n → Fin n → Fin n → ℚ)
    (one : Fin n → ℚ) (x : WrittenLattice n 1) (J : ℕ) (seed : (Fin n → ℚ) × ℚ) :
    (smoothRankOneChain p T one x J seed).events (.on ⊤) ≤ (scalarChainEvents J : ℝ≥0∞) := by
  unfold smoothRankOneChain
  have b := events_forEach (r := (J+1)*2+1) (l := List.range J) (state := some seed)
    (k := fun j state => state.elim (pure none) fun ans =>
      Alg.tries (J+1) (smoothRootPowerAlg p T one x (2^(J-(j+1))) ans)) (by
        intro j _ state
        cases state with
        | none => exact zero_le
        | some a =>
          have bound : (smoothRootPowerAlg p T one x (2^(J-(j+1))) a).events (.on ⊤) ≤ 1 := by
            unfold smoothRootPowerAlg smoothRootAlg sample
            exact events_bind_step (Alg.events_ask _ _)
          change (Alg.tries (J+1) (smoothRootPowerAlg p T one x (2^(J-(j+1))) a)).events (.on ⊤) ≤ _
          simpa only [Nat.cast_add,Nat.cast_one,show (1:ℝ≥0∞)+1 = 2 by norm_num] using events_tries (J+1) bound)
  simpa only [List.length_range,scalarChainEvents,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat] using b

theorem smoothDeterminantDescent_events {n d : ℕ} (p : ℕ) (T : Fin (n+1) → Fin (n+1) → Fin (n+1) → ℚ)
    (one : Fin (n+1) → ℚ) (x : WrittenLattice (n+1) d) (k : ℕ) :
    (smoothDeterminantDescent p T one x k).events (.on ⊤) ≤ (scalarChainEvents (periodSeedDepth p (n+1)) : ℝ≥0∞) :=
  smoothRankOneChain_events p T one _ _ _

theorem binaryDeterminant_events {n : ℕ} (p : ℕ) (T : Fin (n+1) → Fin (n+1) → Fin (n+1) → ℚ)
    (one : Fin (n+1) → ℚ) (x : WrittenLattice (n+1) 2) (k : ℕ) :
    (binaryDeterminant p T one x k).events (.on ⊤) ≤ (scalarChainEvents (periodSeedDepth p (n+1)) : ℝ≥0∞) :=
  events_bind_step (smoothDeterminantDescent_events p T one x k)

theorem writtenScalarRound_events {n : ℕ} (m : ℕ) (T : Fin n → Fin n → Fin n → ℚ)
    (basis : Fin n → Fin 1 → Fin n → ℚ) (phi major center g h : Fin n → ℚ) (rho : ℚ) :
    (writtenScalarRound m T basis phi major center g h rho).events (.on ⊤) ≤ 1 := by
  unfold writtenScalarRound smoothLatticeRoundingAlg sample
  exact events_bind_step (events_bind_step (Alg.events_ask _ _))

def splitProductEvents (n m tries : ℕ) : ℕ :=
  tries*(scalarChainEvents (periodSeedDepth m n)+1)+1+(2*tries+1)

theorem splitProductRound_events {n : ℕ} (m tries : ℕ) (T : Fin (n+1) → Fin (n+1) → Fin (n+1) → ℚ)
    (one : Fin (n+1) → ℚ) (y : WrittenLattice (n+1) 2) (center : Fin (n+1) → ℚ) :
    (splitProductRound m tries T one y center).events (.on ⊤) ≤ (splitProductEvents (n+1) m tries : ℝ≥0∞) := by
  unfold splitProductRound splitProductEvents
  push_cast
  refine events_andThen (events_tries _ (smoothDeterminantDescent_events m T one y 1)) (fun _ => ?_)
  refine (events_tries tries (writtenScalarRound_events m T _ _ _ _ _ _ _)).trans_eq ?_
  rw [show (1:ℝ≥0∞)+1 = 2 by norm_num,mul_comm (tries : ℝ≥0∞) 2]

end SubexponentialFiltration
