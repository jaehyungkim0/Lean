import PrimeFiltration.PeriodImprovementRound
import QL.Data.Real.Rounding

namespace PrimeFiltration.OneField

open QL

/-- The integer measure for repeatedly improving one majorant. -/
def periodImprovementScaleMeasure (s target : ℚ) : ℕ :=
  ceilLog (s/target)

theorem periodImprovementScaleMeasure_poly {Γ : Ctx} {s target : Γ.ι → ℚ}
    (hs : Poly Γ s) (hTarget : Poly Γ target) :
    PolyU Γ fun i => periodImprovementScaleMeasure (s i) (target i) :=
  polyU_ceilLog (hs.rat_div hTarget)

theorem periodImprovementScaleMeasure_lt {s target : ℚ} (hTarget : 0 < target) (above : target < s)
    {Θ : ℕ} (large : 2 ≤ Θ) :
    periodImprovementScaleMeasure (s/(Θ : ℚ)^2) target < periodImprovementScaleMeasure s target := by
  let a := s/target
  let b := (s/(Θ : ℚ)^2)/target
  have aLarge : 1 < a := (one_lt_div hTarget).2 above
  have pos : 0 < s := hTarget.trans above
  have Θtwo : (2 : ℚ) ≤ Θ := by exact_mod_cast large
  have le : b ≤ a/2 := by
    calc
      b = a/(Θ : ℚ)^2 := by dsimp only [a,b]; ring
      _ ≤ _ := by
        have sq : (2 : ℚ) ≤ (Θ : ℚ)^2 := by nlinarith
        gcongr
  have mpos : 0 < ceilLog a := lt_ceilLog_iff.2 (by simpa using aLarge)
  obtain ⟨k,eq⟩ := Nat.exists_eq_succ_of_ne_zero mpos.ne'
  have top := le_two_pow_ceilLog a
  rw [eq, pow_succ] at top
  have bound : b ≤ 2^k := le.trans ((div_le_iff₀ (by norm_num : (0 : ℚ) < 2)).2 top)
  change ceilLog b < ceilLog a
  rw [eq, Nat.lt_succ_iff]
  exact ceilLog_le_iff.2 bound

end PrimeFiltration.OneField
