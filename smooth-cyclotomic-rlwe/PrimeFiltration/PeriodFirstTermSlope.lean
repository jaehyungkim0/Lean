import QL.Lattice.Slope.PolygonOf
import QL.Lattice.Slope.Canonical

namespace PrimeFiltration.OneField

open QL

/-- An approximate subchain bounds the minimum slope of its first
nonzero exact filtration term. -/
theorem periodFirstTerm_muMin_le_gap {V : Type} [Lattice V] [BoundedOrder V]
    (D : Degree V) (C : Finset V) {Y : V} {ε : ℝ}
    (bot : ⊥ ∈ C) (top : ⊤ ∈ C) (terms : ∀ W ∈ C, D.IsTerm W)
    (mem : Y ∈ C) (ne : Y ≠ ⊥) (first : ∀ W ∈ C, ⊥ < W → Y ≤ W)
    (poly : ∀ g ≤ D.rk ⊤, D.polygon g ≤ D.polygonOf C g + ε) :
    ((D.slope ⊥ Y - ε : ℝ) : EReal) ≤ D.muMinOn ⊥ Y := by
  have bY : ⊥ < Y := bot_lt_iff_ne_bot.2 ne
  have sPos : 0 < D.rk Y := D.rk_bot ▸ D.rk_strictMono bY
  have before := D.polygonOf_eq_of_isTerm bot top terms bot mem bY first
    (g := D.rk Y - 1) (by rw [D.rk_bot]; omega) (Nat.sub_le ..)
  rw [D.deg_bot, D.rk_bot, Nat.cast_zero, sub_zero, zero_add, Nat.cast_sub sPos, Nat.cast_one] at before
  have last := (terms Y mem).polygon_rk
  have gap := poly (D.rk Y - 1) ((Nat.sub_le ..).trans (D.rk_le_top Y))
  have deg := D.slope_mul bY
  rw [D.rk_bot, Nat.cast_zero, sub_zero, D.deg_bot, sub_zero] at deg
  have lower : D.slope ⊥ Y - ε ≤ D.succSlope (D.rk Y) := by
    rw [Degree.succSlope, last]
    rw [before] at gap
    linarith only [gap,deg]
  obtain ⟨i,hi,e⟩ := (D.isTerm_iff).1 (terms Y mem)
  cases i with
  | zero => exact False.elim (ne (e.trans D.term_zero))
  | succ i =>
    have ii : i < D.len := hi
    have prev := D.rk_strictMono (D.term_lt_term (Nat.lt_succ_self i) hi)
    rw [e, D.muMinOn_term ii, ← D.succSlope_eq_muTerm prev le_rfl]
    exact_mod_cast (e ▸ lower)

end PrimeFiltration.OneField
