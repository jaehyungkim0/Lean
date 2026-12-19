import SubexponentialFiltration.WeakQualitySchedule

namespace SubexponentialFiltration

open QL PrimeFiltration RankOne

theorem weakQualityDepth_le {N n m k d : ℕ} (_hN : 2 ≤ N) :
    weakQualityDepth N n m k d * (Nat.clog 2 (2*N)-1) ≤
      seedExponent n m k + (Nat.clog 2 (2*N)-1) := by
  unfold weakQualityDepth
  dsimp
  split
  · simp
  · rw [Nat.add_mul,one_mul]
    exact Nat.add_le_add_right ((Nat.div_mul_le_self _ _).trans (Nat.sub_le ..)) _

set_option maxHeartbeats 900000 in
theorem seedExponent_le {N n m k : ℕ} (_hN : 2 ≤ N) (hn : n ≤ N) (hm : m ≤ 2*N^2) :
    let l := Nat.clog 2 (2*N)
    let q := ((2*n)/k+1)*Nat.clog 2 (k+1)
    seedExponent n m k ≤ 20*l+40+2*q := by
  intro l q
  have nl : 2*N ≤ 2^l := Nat.le_pow_clog (by decide) _
  have ncap : n ≤ 2^l := (hn.trans (by omega : N ≤ 2*N)).trans nl
  have mcap : m ≤ 2^(2*l+1) := calc
    _ ≤ 2*N^2 := hm
    _ ≤ (2^l)^2*2 := by
      rw [mul_comm 2]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega : N ≤ 2^l) 2)
    _ = _ := by
      have eq : (2^l : ℕ)^2 = 2^(2*l) := by rw [Nat.mul_comm 2 l,pow_mul]
      rw [eq,← pow_succ]
  have rootCap : periodRootLog n ≤ 2^(l+5) := calc
    _ ≤ 20*n+1 := by
      unfold periodRootLog
      have h := Nat.log2_le_self (20*n)
      omega
    _ ≤ 32*2^l := by
      have h : 0 < (2 : ℕ)^l := by positivity
      omega
    _ = _ := by rw [pow_add]; norm_num; omega
  have acap : blockAmplitude (2*n) k ≤ 2^(l+1+q) := by
    unfold blockAmplitude
    split
    · apply le_trans (Nat.mul_le_mul_left 2
        (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < (2 : ℕ)) (k+1)) _))
      rw [← pow_mul,← pow_succ']
      apply Nat.pow_le_pow_right (by decide)
      have ld : (2*n-1)/k+1 ≤ (2*n)/k+1 :=
        Nat.succ_le_succ (Nat.div_le_div_right (Nat.sub_le _ _))
      have h := Nat.mul_le_mul_right (Nat.clog 2 (k+1)) ld
      dsimp only [q] at *
      rw [Nat.mul_comm (Nat.clog 2 (k+1))]
      omega
    · exact (by omega : 2*n ≤ 2^l).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have amp : 320*(n*m)*n ≤ 2^(4*l+10) := calc
    _ ≤ 2^9 * (2^l*2^(2*l+1))*2^l :=
      Nat.mul_le_mul (Nat.mul_le_mul (by decide) (Nat.mul_le_mul ncap mcap)) ncap
    _ = _ := by simp only [← pow_add]; congr 1; omega
  have allow : seedRoundAllowance n m ≤ 2^(9*l+26) := calc
    _ ≤ 2 * (2^(4*l+10))^2 * 2^(l+5) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left amp 2)) rootCap
    _ = _ := by rw [← pow_mul,← pow_succ',← pow_add]; congr 1; omega
  unfold seedExponent
  apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
  apply max_le
  · change 2^2 ≤ 2^(20*l+40+2*q)
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · calc
      _ ≤ 2^3*2^(9*l+26)*(2*2^(2*l+1)*(2^(l+1+q))^2) := by
        have mul1 : 8*seedRoundAllowance n m ≤ 2^3*2^(9*l+26) :=
          Nat.mul_le_mul_left 8 allow
        have mul2 : 2*m*blockAmplitude (2*n) k^2 ≤ 2*2^(2*l+1)*(2^(l+1+q))^2 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 2 mcap) (Nat.pow_le_pow_left acap 2)
        exact Nat.mul_le_mul mul1 mul2
      _ ≤ _ := by
        rw [← pow_mul,← pow_succ',← pow_add,← pow_add,← pow_add]
        apply Nat.pow_le_pow_right (by decide)
        omega

end SubexponentialFiltration
