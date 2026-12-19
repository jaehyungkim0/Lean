import SubexponentialFiltration.GainBounds
import SubexponentialFiltration.DescendingStage

namespace SubexponentialFiltration

open Real

/-- Values above the maximum degree are never read. Giving those unused
indices the ratio two exposes a globally monotone schedule. -/
def boundedGainRatio (P A J j : ℕ) : ℚ :=
  if j ≤ J then gainRatio P A j else 2

theorem boundedGainSchedule_eq {P A J j : ℕ} (h : j ≤ J) :
    binarySchedule A (boundedGainRatio P A J) j = binarySchedule A (gainRatio P A) j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    cases j with
    | zero => rfl
    | succ j =>
      change boundedGainRatio P A J (j+2)*binarySchedule A (boundedGainRatio P A J) (j+1) =
        gainRatio P A (j+2)*binarySchedule A (gainRatio P A) (j+1)
      rw [boundedGainRatio,ite_eq_left h,ih (by omega)]

theorem boundedGainRatio_ge_two {P A J : ℕ} (hP : 1 ≤ P) (hA : max J 1 ≤ A)
    {j : ℕ} (hj : 2 ≤ j) :
    (2 : ℝ) ≤ boundedGainRatio P A J j := by
  unfold boundedGainRatio
  split
  · rename_i hjJ
    have a : (1 : ℝ) ≤ A := by exact_mod_cast ((le_max_right J 1).trans hA)
    have aj : (j : ℝ) ≤ A := by exact_mod_cast (hjJ.trans ((le_max_left J 1).trans hA))
    apply le_trans _ (gainRatio_bounds (P := P) (A := A) (by omega : 1 ≤ j)).1
    apply (le_div_iff₀ (by positivity)).2
    have root : √(2*(j : ℝ)) ≤ 2*(A : ℝ) := by
      apply Real.sqrt_le_iff.mpr
      constructor
      · positivity
      · have sq : (A : ℝ) ≤ (A : ℝ)^2 := by
          simpa only [pow_one] using pow_le_pow_right₀ a (by decide : 1 ≤ 2)
        nlinarith only [sq,aj,sq_nonneg (A : ℝ)]
    have p : (1 : ℝ) ≤ (P : ℝ)^5 := one_le_pow₀ (by exact_mod_cast hP)
    calc
      _ ≤ 2*(2*(A : ℝ)) := by gcongr
      _ ≤ 800*(P : ℝ)^5*(A : ℝ)^2 := by
        have sq : (A : ℝ) ≤ (A : ℝ)^2 := by
          simpa only [pow_one] using pow_le_pow_right₀ a (by decide : 1 ≤ 2)
        calc
          _ ≤ 4*(A : ℝ)^2 := by linarith only [sq]
          _ ≤ 800*(P : ℝ)^5*(A : ℝ)^2 := by
            refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            linarith only [p]
  · norm_num

theorem boundedGainSchedule_grow {P A J : ℕ} (hP : 1 ≤ P) (hA : max J 1 ≤ A)
    {j : ℕ} (hj : 2 ≤ j) :
    ((2*j : ℕ) : ℝ) ≤ binarySchedule A (boundedGainRatio P A J) (j-1) := by
  let r := boundedGainRatio P A J
  have a : (1 : ℝ) ≤ A := by exact_mod_cast ((le_max_right J 1).trans hA)
  have b : (2 : ℝ) ≤ 4*(A : ℝ)^2 := by nlinarith only [one_le_pow₀ (n := 2) a]
  have step := binarySchedule_step (show (0 : ℝ) < 2 by norm_num) b
    (fun k hk => boundedGainRatio_ge_two hP hA hk)
  have h (k : ℕ) : 1 ≤ k → (2*(k+1) : ℝ) ≤ binarySchedule A r k := by
    induction k with
    | zero => omega
    | succ k ih =>
      intro _
      cases k with
      | zero =>
        norm_num [binarySchedule]
        exact (le_max_right J 1).trans hA
      | succ k =>
        have le := ih (by omega : 1 ≤ k+1)
        have w := step (k+1)
        push_cast at le ⊢
        nlinarith only [le,w,Nat.cast_nonneg (α := ℝ) k]
  have out := h (j-1) (by omega)
  rw [← Nat.cast_add_one, Nat.sub_add_cancel (by omega : 1 ≤ j)] at out
  simpa only [Nat.cast_mul,Nat.cast_ofNat] using out

theorem boundedGainSchedule_advance {P A J j : ℕ} (hA : 0 < A) (hP : 1 ≤ P)
    (hj : 2 ≤ j) (hi : j ≤ J) :
    800*(P : ℝ)^5*(A : ℝ)^2*(binarySchedule A (boundedGainRatio P A J) (j-1) : ℝ)/√(2*(j : ℝ)) ≤
      binarySchedule A (boundedGainRatio P A J) j := by
  have pos := binarySchedule_pos hA (r := gainRatio P A) (fun k _ => by
    unfold gainRatio
    have : 0 < P := hP
    unfold binaryAspectMultiplier
    positivity) (j-1)
  have step := (gainRatio_bounds (P := P) (A := A) (by omega : 1 ≤ j)).1
  rw [boundedGainSchedule_eq (show j-1 ≤ J by omega),boundedGainSchedule_eq hi]
  have eq : binarySchedule A (gainRatio P A) j =
      gainRatio P A j * binarySchedule A (gainRatio P A) (j-1) := by
    obtain ⟨k,rfl⟩ : ∃ k, j = k+2 := ⟨j-2,by omega⟩
    rfl
  rw [eq,Rat.cast_mul]
  calc
    _ = (800*(P : ℝ)^5*(A : ℝ)^2/√(2*(j : ℝ)))*
        (binarySchedule A (gainRatio P A) (j-1) : ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right step (Rat.cast_nonneg.mpr pos.le)

end SubexponentialFiltration
