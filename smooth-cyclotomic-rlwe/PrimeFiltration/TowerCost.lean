import Std

/-! Integer resource bounds for a tower whose recursive calls reset their input length.
The arguments `base` and `step` are local bounds. Applications must establish those bounds
for their actual algorithm. -/

namespace PrimeFiltration

/-- Each level sees the same bound `H` on the size of the recursive input. -/
theorem resetCost (T : Nat → Nat → Nat) (H C : Nat)
    (base : ∀ x, T 0 x ≤ H * x ^ C)
    (step : ∀ i x, T (i + 1) x ≤ H * x ^ C * (T i H + 1))
    (i x : Nat) :
    T i x + 1 ≤ (H * x ^ C + 1) * (H * H ^ C + 1) ^ i := by
  induction i generalizing x with
  | zero => simpa using Nat.succ_le_succ (base x)
  | succ i ih =>
    have atReset := ih H
    rw [← Nat.pow_succ'] at atReset
    have positive := Nat.one_le_pow (i + 1) (H * H ^ C + 1) (Nat.zero_lt_succ _)
    calc
      T (i + 1) x + 1 ≤ H * x ^ C * (T i H + 1) + 1 := Nat.succ_le_succ (step i x)
      _ ≤ H * x ^ C * (H * H ^ C + 1) ^ (i + 1) + 1 :=
        Nat.succ_le_succ (Nat.mul_le_mul_left _ atReset)
      _ ≤ (H * x ^ C + 1) * (H * H ^ C + 1) ^ (i + 1) := by
        rw [Nat.add_mul, Nat.one_mul]
        exact Nat.add_le_add_left positive _

/-- If reset size is at most the chosen cap `2^s` and depth is at most `s`,
the tower costs at most an exponential in a quadratic polynomial in `s`,
times a polynomial in the original precision `x`. -/
theorem quadraticExponent (T : Nat → Nat → Nat) (s C i x : Nat) (depth : i ≤ s)
    (base : ∀ y, T 0 y ≤ 2 ^ s * y ^ C)
    (step : ∀ j y, T (j + 1) y ≤ 2 ^ s * y ^ C * (T j (2 ^ s) + 1)) :
    T i x + 1 ≤ (x ^ C + 1) * 2 ^ (s + (s * (C + 1) + 1) * s) := by
  have cap : 2 ^ s * (2 ^ s) ^ C + 1 ≤ 2 ^ (s * (C + 1) + 1) := by
    rw [← Nat.pow_mul, ← Nat.pow_add, Nat.mul_add, Nat.mul_one, Nat.add_comm (s*C) s,
      Nat.pow_succ]
    have pos : 1 ≤ 2 ^ (s + s * C) := Nat.one_le_two_pow
    omega
  have front : 2 ^ s * x ^ C + 1 ≤ (x ^ C + 1) * 2 ^ s := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (x ^ C)]
    exact Nat.add_le_add_left Nat.one_le_two_pow _
  have power := Nat.le_trans (Nat.pow_le_pow_left cap i)
    (Nat.pow_le_pow_right (by exact Nat.two_pow_pos _) depth)
  calc
    T i x + 1 ≤ _ := resetCost T (2 ^ s) C base step i x
    _ ≤ ((x ^ C + 1) * 2 ^ s) * (2 ^ (s * (C + 1) + 1)) ^ s :=
      Nat.mul_le_mul front power
    _ = _ := by rw [Nat.mul_assoc, ← Nat.pow_mul, ← Nat.pow_add]

end PrimeFiltration
