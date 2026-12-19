import SubexponentialFiltration.BinaryEvents
import SubexponentialFiltration.ScheduledPlane
import SubexponentialFiltration.WeakScheduleCost
import QL.P01.Maps.Hom

namespace SubexponentialFiltration

open QL QL.P01 QL.Maps QL.Shape QL.Square QL.Descent PrimeFiltration OneField RankOne

private theorem alphaBinary_card (j : ℕ) :
    Fintype.card (AlphaEven binaryInterior (2*j)) ≤ (1+2*j)^4 := by
  exact (Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans
    ((card_alpha_le binaryInterior).trans (by simpa using (pow_delta0_le (δ := 2) (m := 2*j))))

def ascendEventsMajor (J : ℕ) : ℕ :=
  7 + ((1+(1+2*J)^4*(1+(((1+2*J)^4+2)*2+1))) +
    (3*(3*(scalarChainEvents (48*(2*J+1)*(cLow 2+1)+1) +
      filteredEventBudget ((1+2*J)^4)+1)+1+1)+1))+2

theorem ascendOnceEvents_le {j J : ℕ} (le : j ≤ J) :
    ascendOnceEvents j ≤ ascendEventsMajor J := by
  have C (a : ℕ) (h : a ≤ Fintype.card (AlphaEven binaryInterior (2*j))) : a ≤ (1+2*J)^4 :=
    (h.trans (alphaBinary_card j)).trans (Nat.pow_le_pow_left (by omega) 4)
  have lo := C _ (Finset.card_le_univ (writtenQuadricLowSet binaryInterior j))
  have hi := C _ (Finset.card_le_univ (writtenTableauHighSet binaryInterior j))
  have size : writtenShapeRank ((2*j) • ω 2 1) ≤ 2*J+1 := by
    rw [binaryShapeRank_row]
    omega
  have rounds : tableauRoundCount (writtenShapeRank ((2*j) • ω 2 1)) (cLow 2) ≤
      48*(2*J+1)*(cLow 2+1)+1 := by
    unfold tableauRoundCount
    exact Nat.succ_le_succ ((Nat.log2_le_self _).trans (by gcongr))
  unfold ascendOnceEvents ascendEventsMajor quadricEventBudget lowRankEventBudget filteredEventBudget scalarChainEvents
  gcongr

theorem descendOnceEvents_le {j J : ℕ} (le : j ≤ J) :
    descendOnceEvents j ≤ filteredEventBudget (J+1) := by
  have card : Fintype.card (Path (j • ω 2 1) (j • ω 2 1)) ≤ J+1 := by
    apply (Path.card_le _ _).trans
    rw [← writtenShapeRank_eq_dimV,binaryShapeRank_row]
    omega
  unfold descendOnceEvents filteredEventBudget
  gcongr

theorem passEventBudget_le {J attempts : ℕ} {f : ℕ → ℕ} {C : ℕ}
    (h : ∀ i ≤ J, f i ≤ C) :
    passEventBudget J attempts f ≤ 1+J*(1+(attempts*((J+1)*C+1)+1)) := by
  have sz : (∑ i ∈ Finset.range (J+1), f i) ≤ (J+1)*C := by
    calc
      _ ≤ ∑ _ ∈ Finset.range (J+1), C :=
        Finset.sum_le_sum fun i hi => h i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
      _ = _ := by simp
  unfold passEventBudget
  gcongr
  exact Nat.sub_le _ _

def binaryBodyMajor (n m J : ℕ) : ℕ :=
  let a := binaryAttempts J
  let pass C := 1+J*(1+(a*((J+1)*C+1)+1))
  2*((a*2+1+2*(detTableEvents n m (2*J) a +
    (pass (ascendEventsMajor J) +
      (pass (filteredEventBudget (J+1))+(a*(filteredEventBudget (J+1)+1)+1)))))+1)+1

theorem planeBodyEvents_le {n m J : ℕ} (hJ : 1 ≤ J) :
    planeBodyEvents n m J ≤ binaryBodyMajor n m J := by
  unfold binaryBodyMajor planeBodyEvents improveEventBudget
  have a := passEventBudget_le (J := J) (attempts := binaryAttempts J)
    (fun _ h => ascendOnceEvents_le h)
  have b := passEventBudget_le (J := J) (attempts := binaryAttempts J)
    (fun _ h => descendOnceEvents_le h)
  have c := descendOnceEvents_le hJ
  dsimp only
  gcongr

/-- Explicit conversion from a single-node polynomial bound to a
subexponential event bound for the full recursion tree. -/
theorem scheduledPlaneEvents_dyadic {N n m k c : ℕ} (hN : 2 ≤ N)
    (seed : 3*splitProductEvents n m 6+1 ≤ 2^(c*Nat.clog 2 (2*N)))
    (node : 2*binaryBodyMajor n m (gainLastIndex N weakGainExponent)+2 ≤ 2^(c*Nat.clog 2 (2*N))) :
    scheduledPlaneEvents N n m k ≤
      2^(c*(2*seedExponent n m k+3*Nat.clog 2 (2*N))) := by
  let l := Nat.clog 2 (2*N)
  let d := weakQualityDepth N n m k weakGainExponent
  have l2 : 2 ≤ l := by
    have h := Nat.le_pow_clog (by decide : 1 < (2 : ℕ)) (2*N)
    by_contra! ht
    rcases show l = 0 ∨ l = 1 by omega with e | e <;> rw [show Nat.clog 2 (2*N) = l from rfl,e] at h <;> norm_num at h <;> omega
  have hJ : 1 ≤ gainLastIndex N weakGainExponent :=
    (weakQualityDepth_bounds (n := n) (m := m) (k := k) hN weakGainExponent_pos).1
  have exp := weakQualityDepth_le (n := n) (m := m) (k := k) (d := weakGainExponent) hN
  have lim : d*l ≤ 2*seedExponent n m k+2*l := by
    have le : l ≤ 2*(l-1) := by omega
    have mul := Nat.mul_le_mul_left d le
    change d*(l-1) ≤ seedExponent n m k+(l-1) at exp
    rw [← Nat.mul_assoc, Nat.mul_comm d 2,Nat.mul_assoc] at mul
    omega
  have nd : 2*planeBodyEvents n m (gainLastIndex N weakGainExponent)+2 ≤ 2^(c*l) :=
    (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (planeBodyEvents_le hJ)) 2).trans node
  calc
    _ ≤ 2^(c*l)*(2^(c*l))^d := Nat.mul_le_mul seed (Nat.pow_le_pow_left nd _)
    _ = 2^(c*(l+d*l)) := by rw [← pow_mul,← pow_add]; congr 1; ring
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by omega))

end SubexponentialFiltration
