import Mathlib.Data.Nat.Size
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Bitwise

namespace SubexponentialFiltration

/-- Decidable power-of-two test: `isPow2Nat M = true ↔ ∃ k, M = 2 ^ k`. -/
def isPow2Nat (M : ℕ) : Bool :=
  decide (0 < M ∧ M = 2 ^ (M.size - 1))

theorem size_two_pow (k : ℕ) : (2 ^ k).size = k + 1 := by
  have h1 : (2 ^ k).size ≤ k + 1 :=
    Nat.size_le.mpr (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self k))
  have h2 : k < (2 ^ k).size :=
    Nat.lt_size.mpr le_rfl
  omega

theorem isPow2Nat_iff {M : ℕ} : isPow2Nat M = true ↔ ∃ k : ℕ, M = 2 ^ k := by
  unfold isPow2Nat
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨_, h⟩
    exact ⟨M.size - 1, h⟩
  · rintro ⟨k, rfl⟩
    refine ⟨Nat.pow_pos (by decide), ?_⟩
    rw [size_two_pow, Nat.add_sub_cancel]

/-- The separation factor `γ_d = 2 ^ ⌈8 / d⌉` from Section 3 of the paper.
For `d ≥ 8`, `gammaD d = 2`; for every `d ≥ 1`, `256 ≤ (gammaD d) ^ d`. -/
def gammaD (d : ℕ) : ℕ :=
  2 ^ ((8 + d - 1) / d)

theorem gammaD_pos (d : ℕ) : 0 < gammaD d :=
  Nat.pow_pos (by decide)

theorem gammaD_ge_two {d : ℕ} (hd : 1 ≤ d) : 2 ≤ gammaD d := by
  unfold gammaD
  have h1 : 1 ≤ (8 + d - 1) / d := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    omega
  exact le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) h1)

theorem gammaD_eq_two {d : ℕ} (hd : 8 ≤ d) : gammaD d = 2 := by
  unfold gammaD
  have h1 : (8 + d - 1) / d = 1 := by
    apply Nat.div_eq_of_lt_le
    · omega
    · omega
  rw [h1, pow_one]

theorem eight_le_mul_ceil_div {d : ℕ} (hd : 1 ≤ d) : 8 ≤ d * ((8 + d - 1) / d) := by
  have hmod := Nat.div_add_mod (8 + d - 1) d
  have hlt : (8 + d - 1) % d < d := Nat.mod_lt _ (by omega)
  omega

theorem two_fifty_six_le_gammaD_pow {d : ℕ} (hd : 1 ≤ d) : 256 ≤ (gammaD d) ^ d := by
  unfold gammaD
  rw [← pow_mul, mul_comm]
  exact le_trans (by decide : 256 ≤ 2 ^ 8)
    (Nat.pow_le_pow_right (by decide) (eight_le_mul_ceil_div hd))

/-- The three-branch mean-square error energy cap `U` from Lemma 1 and Section 3:
- `F = K`, `M` power of two: `n H^2` (where `n = φ(M)`),
- `F = K`, `M` not power of two: `M H^2`,
- `F ⊂neq K`: `M n d H^2`. -/
def subexpErrorEnergyCap (M d H : ℕ) : ℕ :=
  if d = M.totient then
    if isPow2Nat M then M.totient * H ^ 2 else M * H ^ 2
  else
    M * M.totient * d * H ^ 2

/-- The root-discriminant cap `D` from Section 3: `n = φ(M)` when `F = K` and `M` is a
power of two, and `M` in all other cases. -/
def subexpDiscrCap (M d : ℕ) : ℕ :=
  if d = M.totient ∧ isPow2Nat M = true then M.totient else M

/-- The three-branch modulus condition (eq. (6) of Theorem 1):
- `F = K`, `M` power of two: `q ≥ max {8 γ_n^2 n H^2, 4 n^2}`,
- `F = K` otherwise: `q ≥ max {8 γ_n^2 M H^2, 4 M^2}`,
- `F ⊂neq K`: `q ≥ max {8 γ_d^2 M n d H^2, 4 M^2}`. -/
def SubexpModulusCond (M d H q : ℕ) : Prop :=
  max (8 * (gammaD d) ^ 2 * subexpErrorEnergyCap M d H) (4 * (subexpDiscrCap M d) ^ 2) ≤ q

theorem subexpErrorEnergyCap_pos {M d H : ℕ} (hM : 3 ≤ M) (hd : 1 ≤ d) (hH : 1 ≤ H) :
    0 < subexpErrorEnergyCap M d H := by
  have hφ : 0 < M.totient := Nat.totient_pos.mpr (by omega)
  have hH2 : 0 < H ^ 2 := Nat.pow_pos (by omega)
  unfold subexpErrorEnergyCap
  split_ifs
  · exact Nat.mul_pos hφ hH2
  · exact Nat.mul_pos (by omega) hH2
  · exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) hφ) (by omega)) hH2

theorem subexpDiscrCap_pos {M d : ℕ} (hM : 3 ≤ M) : 0 < subexpDiscrCap M d := by
  have hφ : 0 < M.totient := Nat.totient_pos.mpr (by omega)
  unfold subexpDiscrCap
  split_ifs <;> omega

end SubexponentialFiltration
