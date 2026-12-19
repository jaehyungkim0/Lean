import SubexponentialFiltration.BlockEventBound
import SubexponentialFiltration.Ambient

namespace SubexponentialFiltration

open Real PrimeFiltration

/- The extra additive event used by the full scheduler can have the
same cost allowance as any other event, including at the smallest conductor. -/
theorem eventExponent :
    ∃ C : ℝ, 0 < C ∧ ∀ {M m d : ℕ}, 3 ≤ M → 3 ≤ m →
      2 ≤ m.totient → m.totient ≤ 2*M.totient → d ≤ m.totient →
      (((scheduledPlaneEvents m.totient d m (chooseBlock m.totient)+1) *
        2^(chooseBlock m.totient) : ℕ) : ℝ) ≤
      2 * Real.exp (C * Real.sqrt ((M.totient : ℝ) * Real.log (2*M.totient))) := by
  obtain ⟨C,hC,h⟩ := blockEventBound
  refine ⟨2*C,by positivity,?_⟩
  intro M m d hM _ hm le hn
  let k := chooseBlock m.totient
  have t := h hm hn (conductor_le_two_totient_sq m)
  have one : 1 ≤ scheduledPlaneEvents m.totient d m k := by
    unfold scheduledPlaneEvents
    apply Nat.mul_pos (by omega)
    exact pow_pos (by omega) _
  have pair :
      (scheduledPlaneEvents m.totient d m k+1)*2^k ≤
        2*(scheduledPlaneEvents m.totient d m k * 2^k) := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  have hM₂ : 2 ≤ M.totient := Nat.le_of_dvd (Nat.totient_pos.mpr (by omega))
    (even_iff_two_dvd.mp (Nat.totient_even (by omega)))
  have e := (enlarged_ambient_exponents (n := M.totient) (d := m.totient)
    (by exact_mod_cast hM₂) (by exact_mod_cast (show 1 ≤ m.totient from by omega))
    (by exact_mod_cast le)).1
  calc
    _ ≤ (2 : ℝ) * ↑(scheduledPlaneEvents m.totient d m k * 2^k : ℕ) := by exact_mod_cast pair
    _ ≤ 2 * Real.exp (C * Real.sqrt ((m.totient : ℝ) * Real.log (2*m.totient))) :=
      mul_le_mul_of_nonneg_left t (by norm_num)
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_left e hC.le])

end SubexponentialFiltration
