import SubexponentialFiltration.StageCalibration
import SubexponentialFiltration.DeterminantAmplitude

namespace SubexponentialFiltration

open QL QL.P01 QL.Shape QL.Square QL.Descent PrimeFiltration OneField

private theorem add_one_le_next_power {x q a : ℕ} (hq : 2 ≤ q) (h : x ≤ q^a) :
    x+1 ≤ q^(a+1) := by
  rw [pow_succ]
  have pos : 1 ≤ q^a := Nat.succ_le_iff.mpr (pow_pos (by omega : 0 < q) _)
  calc
    _ ≤ q^a+1 := Nat.add_le_add_right h 1
    _ ≤ q^a*2 := by omega
    _ ≤ _ := Nat.mul_le_mul_left _ hq

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2300000 in
/-- A fixed exponent suffices for the actual rational ascent calibration.
The dependence on the chosen maximum tensor degree is logarithmic. -/
theorem stageCalibration_uniform_power :
    ∃ C : ℕ, ∀ {N n m J : ℕ}, 2 ≤ N → n ≤ N → m ≤ 2*N^2 →
      let q := 2*N*((2*J).log2+2)
      stageCalibration m n J (determinantAmplitude n m) ≤ q^C := by
  let K := 200+cLow 2+1+3+66
  let e := K
  have c0 : K ≤ 2^e := (Nat.lt_pow_self (by decide : 1 < (2 : ℕ))).le
  clear_value e
  refine ⟨90+24+2*(182*(e+4)+1)+37,?_⟩
  intro N n m J hN hn hm q
  have qN : N ≤ q := by
    dsimp [q]
    calc
      N ≤ 2*N := by omega
      _ ≤ _ := Nat.le_mul_of_pos_right _ (by omega)
  have q2 : 2 ≤ q := hN.trans qN
  have q1 : 1 ≤ q := by omega
  have logQ : (2*J).log2+1 ≤ q := by
    have h : (2*J).log2+2 ≤ q := Nat.le_mul_of_pos_left _ (by positivity : 0 < 2*N)
    omega
  have qgood : 3 ≤ q := by
    dsimp only [q]
    calc
      3 ≤ 2*N := by omega
      _ ≤ _ := Nat.le_mul_of_pos_right _ (by omega)
  clear_value q
  let d := n*m+1
  have nm : n*m ≤ 2*q^3 := calc
    _ ≤ N*(2*N^2) := Nat.mul_le_mul hn hm
    _ = 2*N^3 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left qN _)
  have q3 : 1 ≤ q^3 := Nat.succ_le_iff.mpr (pow_pos (by omega : 0 < q) _)
  have dQ : d ≤ q^4 := calc
    _ ≤ 2*q^3+1 := Nat.add_le_add_right nm _
    _ ≤ (2+1)*q^3 := by omega
    _ ≤ q*q^3 := Nat.mul_le_mul_right _ qgood
    _ = _ := by ring
  have qQ4 : q ≤ q^4 := by simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < q) (by decide : 1 ≤ 4)
  have d4 : 1 ≤ q^4 := q1.trans qQ4
  let Δ := 200+cLow 2+n*m+3*n+66*((2*J).log2+1)
  have delta : Δ ≤ q^(e+4) := calc
    _ ≤ 200+cLow 2+q^4+3*q^4+66*q^4 := by
      have nn : n ≤ q^4 := (hn.trans qN).trans qQ4
      have ll := logQ.trans qQ4
      have nd : n*m ≤ q^4 := (Nat.le_succ _).trans dQ
      dsimp only [Δ]
      gcongr
    _ ≤ K*q^4 := by
      have le := Nat.mul_le_mul_left (200+cLow 2) d4
      dsimp only [K]
      simp only [Nat.add_mul,one_mul] at *
      omega
    _ ≤ q^e*q^4 := Nat.mul_le_mul_right _ (c0.trans (Nat.pow_le_pow_left q2 _))
    _ = _ := (pow_add _ _ _).symm
  have delta182 : Δ^182+1 ≤ q^(182*(e+4)+1) := by
    have le := Nat.pow_le_pow_left delta 182
    rw [← pow_mul,Nat.mul_comm] at le
    exact add_one_le_next_power q2 le
  have amp : determinantAmplitude n m + 1 ≤ q^37 := by
    have b : determinantAmplitude n m ≤ q^36 := calc
      _ ≤ q^20*(q^4)^4 := Nat.mul_le_mul (Nat.pow_le_pow_left q2 _) (Nat.pow_le_pow_left dQ _)
      _ = _ := by rw [← pow_mul, ← pow_add]
    exact add_one_le_next_power q2 (a := 36) b
  change 2^90*d^6*(Δ^182+1)^2*(determinantAmplitude n m+1) ≤ _
  calc
    _ ≤ q^90*(q^4)^6*(q^(182*(e+4)+1))^2*q^37 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left q2 _) (Nat.pow_le_pow_left dQ _))
        (Nat.pow_le_pow_left delta182 _)) amp
    _ = _ := by
      rw [← pow_mul,← pow_mul,← pow_add,← pow_add,← pow_add,Nat.mul_comm (182*(e+4)+1) 2]

end SubexponentialFiltration
