import PrimeFiltration.PeriodPolygonBoundCost

namespace PrimeFiltration.OneField

open QL QL.Approx Real

private theorem integer_difference_large (a b : ℕ) :
    (a : ℝ) - b = 0 ∨ 1 ≤ |(a : ℝ) - b| := by
  rcases lt_trichotomy a b with h|rfl|h
  · right
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (Nat.cast_le.2 h.le))]
    have step : (a : ℝ) + 1 ≤ b := by exact_mod_cast h
    linarith
  · simp
  · right
    rw [abs_of_nonneg (sub_nonneg.2 (Nat.cast_le.2 h.le))]
    have step : (b : ℝ) + 1 ≤ a := by exact_mod_cast h
    linarith

/-- Rank differences in the interpolation coefficients are integral, so a
nonzero denominator has absolute value at least one. The point logarithms
are bounded by their rational encodings. -/
theorem periodPolygonHeight_bounded {Γ : Ctx} {n g : Γ.ι → ℕ} {P : Γ.ι → List (ℕ × ℚ)}
    (hP : Poly Γ P) (hg : Poly Γ g) (gBound : PBd Γ g)
    (left : PBd Γ fun i => (lastLe (P i) (g i)).1)
    (right : PBd Γ fun i => (firstGt (P i) (g i)).1) :
    PBdR Γ fun i => heightAt (n i) (P i) (g i) := by
  let L i := lastLe (P i) (g i)
  let R i := firstGt (P i) (g i)
  have lgL := PLog.ratCast (hP.lastLe hg).snd
  have lgR := PLog.ratCast (hP.firstGt hg).snd
  have diff : ∀ i, ((R i).1 : ℝ) - (L i).1 = 0 ∨ 1 ≤ |((R i).1 : ℝ) - (L i).1| :=
    fun i => integer_difference_large (R i).1 (L i).1
  have a := ((PBdR.natCast right).sub (.natCast gBound)).div diff
  have b := ((PBdR.natCast gBound).sub (.natCast left)).div diff
  refine (((a.mul lgL).add (b.mul lgR)).neg.div_natCast (n := fun i => 2*n i)).congr fun i => ?_
  simp only [heightAt, L, R, Rat.cast_div, Rat.cast_sub, Rat.cast_natCast]

end PrimeFiltration.OneField
