import PrimeFiltration.SmoothTotientTarget
import Mathlib.GroupTheory.Perm.Cycle.Type

namespace PrimeFiltration

open Module NumberField

/-- A tower ending in the given field, with each preceding level an actual subfield.
Its bottom field has degree one over the rationals. -/
def HasBoundedPrimeTower (b : ℝ) :
    ℕ → (F : Type) → [Field F] → [NumberField F] → Prop
  | 0, F, _, _ => finrank ℚ F = 1
  | s + 1, F, _, _ => ∃ E : IntermediateField ℚ F,
      (finrank E F).Prime ∧ (finrank E F : ℝ) ≤ b ∧ HasBoundedPrimeTower b s E

private theorem abelian_prime_tower (d : ℕ) (b : ℝ) :
    ∀ (F : Type) [Field F] [NumberField F] [IsAbelianGalois ℚ F],
      finrank ℚ F = d → (∀ p : ℕ, p.Prime → p ∣ d → (p : ℝ) ≤ b) →
        ∃ s, 2^s ≤ d ∧ HasBoundedPrimeTower b s F := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro F field nf abelian degree smooth
    by_cases one : d = 1
    · exact ⟨0, by simp [one], degree.trans one⟩
    let p := d.minFac
    have prime : p.Prime := Nat.minFac_prime one
    have div : p ∣ d := Nat.minFac_dvd d
    let : Fact p.Prime := ⟨prime⟩
    obtain ⟨σ, hσ⟩ := exists_prime_orderOf_dvd_card' (G := F ≃ₐ[ℚ] F) p
      (by rwa [IsGalois.card_aut_eq_finrank, degree])
    let E := IntermediateField.fixedField (Subgroup.zpowers σ)
    have step : finrank E F = p := by
      dsimp only [E]
      rw [IntermediateField.finrank_fixedField_eq_card, Nat.card_zpowers, hσ]
    have mult := finrank_mul_finrank ℚ E F
    rw [degree, step] at mult
    have smaller : finrank ℚ E < d := by
      have := Nat.mul_lt_mul_of_pos_left prime.one_lt (finrank_pos (R := ℚ) (M := E))
      simpa [mult] using this
    obtain ⟨s, size, tower⟩ := ih _ smaller E rfl fun q hq dq =>
      smooth q hq (dq.trans ⟨p, mult.symm⟩)
    refine ⟨s+1, ?_, E, step ▸ prime, step ▸ smooth p prime div, tower⟩
    rw [pow_succ, ← mult]
    exact Nat.mul_le_mul size prime.two_le

/-- Every cyclotomic subfield has a tower of smoothness-bounded prime steps,
of length at most the binary logarithm of the conductor. -/
theorem cyclotomic_subfield_prime_tower {m : ℕ} [NeZero m] {b : ℝ}
    {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {m} ℚ K]
    (smooth : TotientSmooth m b) (F : IntermediateField ℚ K) :
    ∃ s ≤ Nat.log 2 m, HasBoundedPrimeTower b s F := by
  let := IsCyclotomicExtension.isAbelianGalois {m} ℚ K
  have mult := finrank_mul_finrank ℚ F K
  rw [IsCyclotomicExtension.Rat.finrank m K] at mult
  have div : finrank ℚ F ∣ m.totient := ⟨_, mult.symm⟩
  obtain ⟨s, size, tower⟩ := abelian_prime_tower _ b F rfl fun q prime dq =>
    smooth q prime (dq.trans div)
  exact ⟨s, (Nat.le_log_iff_pow_le (by decide) (NeZero.ne m)).2
    (size.trans ((Nat.le_of_dvd (Nat.totient_pos.mpr (NeZero.pos m)) div).trans (Nat.totient_le m))), tower⟩

end PrimeFiltration
