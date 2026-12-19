import SubexponentialFiltration.SeedCalibration
import SubexponentialFiltration.UniformImprovement

namespace SubexponentialFiltration

open QL PrimeFiltration

def seedExponent (n m k : ℕ) : ℕ :=
  Nat.clog 2 (max 4 (8 * seedRoundAllowance n m * (2*m*blockAmplitude (2*n) k^2)))

def weakQualityAt (N n m k j : ℕ) : ℕ :=
  2 ^ (seedExponent n m k - j * (Nat.clog 2 (2*N)-1))

def weakQualityDepth (N n m k d : ℕ) : ℕ :=
  let s := Nat.clog 2 (2*N)
  let e := seedExponent n m k
  if e < s*(4*d) then 0 else (e-s*(4*d))/(s-1)+1

theorem weakQualityAt_initial (N n m k : ℕ) :
    weakQualityAt N n m k 0 = seedApproxFactor n m k := by
  simp [weakQualityAt,seedExponent,seedApproxFactor]

theorem weakQualityDepth_bounds {N n m k d : ℕ} (hN : 2 ≤ N) (hd : 1 ≤ d) :
    let b := gainDyadicBase N
    let R := b^d
    let J := gainLastIndex N d
    let depth := weakQualityDepth N n m k d
    let A := weakQualityAt N n m k
    1 ≤ J ∧ 1 ≤ R ∧ R^4 = 2*J ∧ A depth ≤ R^4 ∧
    ∀ j < depth, R^4 ≤ A j ∧ 2*A j = b*A (j+1) := by
  intro b R J depth A
  let s := Nat.clog 2 (2*N)
  let e := seedExponent n m k
  let t := s*(4*d)
  have sTwo : 2 ≤ s := by
    have h := Nat.le_pow_clog (by decide : 1 < (2 : ℕ)) (2*N)
    by_contra! he
    have hs : s = 0 ∨ s = 1 := by omega
    change 2*N ≤ 2^s at h
    rcases hs with hs | hs <;> rw [hs] at h <;> norm_num at h <;> omega
  have sPos : 0 < s-1 := by omega
  have tBig : s ≤ t := by
    have q : 1 ≤ 4*d := by omega
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left s q
  have Rdef : R^4 = 2^t := by
    dsimp [R,b,gainDyadicBase,t,s]
    rw [← pow_mul,← pow_mul,Nat.mul_comm d 4]
  have r1 : 1 ≤ R := by
    have hp : 0 < R := by dsimp [R,b,gainDyadicBase]; positivity
    exact hp
  have div : R^4 = 2*J := by
    change R^4 = 2*(b^(4*d)/2)
    rw [show b^(4*d) = R^4 by dsimp [R]; rw [← pow_mul,Nat.mul_comm d 4],Rdef]
    symm
    exact Nat.mul_div_cancel' (dvd_pow_self 2 (by omega : t ≠ 0))
  have j1 : 1 ≤ J := by
    have r := pow_pos (show 0 < R from r1) 4
    omega
  refine ⟨j1,r1,div,?_,?_⟩
  · change 2^(e-depth*(s-1)) ≤ R^4
    rw [Rdef]
    apply Nat.pow_le_pow_right (by decide)
    change e-(if e<t then 0 else (e-t)/(s-1)+1)*(s-1) ≤ t
    split
    · rename_i h
      simpa using h.le
    · rename_i h
      have rem := Nat.mod_lt (e-t) sPos
      have eq := Nat.mod_add_div (e-t) (s-1)
      rw [Nat.add_mul,one_mul,mul_comm ((e-t)/(s-1))]
      omega
  · intro j hj
    have large : e ≥ t := by
      by_contra! small
      change j < (if e<t then 0 else (e-t)/(s-1)+1) at hj
      simp [small] at hj
    have nth : j ≤ (e-t)/(s-1) := by
      change j < (if e<t then 0 else (e-t)/(s-1)+1) at hj
      simpa [Nat.not_lt.mpr large] using hj
    have bound : j*(s-1) ≤ e-t := by
      have h := (Nat.mul_le_mul_left (s-1) nth).trans (Nat.mul_div_le (e-t) (s-1))
      rwa [Nat.mul_comm j (s-1)]
    have next : (j+1)*(s-1) ≤ e := by rw [Nat.add_mul,one_mul]; omega
    refine ⟨?_,?_⟩
    · change R^4 ≤ 2^(e-j*(s-1))
      rw [Rdef]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    · change 2*2^(e-j*(s-1)) = 2^s*2^(e-(j+1)*(s-1))
      rw [← pow_succ',← pow_add]
      congr 1
      rw [Nat.add_mul,one_mul]
      omega

end SubexponentialFiltration
