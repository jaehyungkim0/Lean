import PrimeFiltration.PeriodImprovementOuterTransition
import PrimeFiltration.PeriodImprovementOuterMagnitude
import QL.Data.Sizes.Log

namespace PrimeFiltration.OneField

open QL Matrix

/-- A noninitial outer state is at an exact iterate and its comparison
metric has denominators on the grid computed at the preceding scale. -/
def WrittenImprovementOuterState {n r : ℕ} (p Θ : ℕ)
    (table : Fin n → Fin n → Fin n → ℚ) (T : WrittenCovariance (n := n) (r := r))
    (a₀ stop : ℚ) (initial c : WrittenNormalizedMajorant n r) : Prop :=
  c = initial ∨ ∃ k,
    k + 1 + periodImprovementScaleMeasure c.2.2 stop ≤ periodImprovementScaleMeasure initial.2.2 stop ∧
    c.2.2 = periodImprovementIterateScale Θ initial.2.2 (k+1) ∧
    ∀ i j t, (c.2.1 i j t).den ≤ 3*periodNormalizeGrid p table T
      (writtenImprovementRawScale Θ a₀ (periodImprovementIterateScale Θ initial.2.2 k))

/-- Rational coordinate height bounds lift to the written matrix encoding. -/
theorem writtenImprovementMatrix_small {Γ : Ctx} {n r : Γ.ι → ℕ} {d : Γ.ι → ℕ}
    {b : Γ.ι → ℚ} (hn : PolyU Γ n) (hr : PolyU Γ r) (hd : Poly Γ d) (hb : Poly Γ b) :
    Small Γ (fun i => WrittenCovariance (n := n i) (r := r i)) fun i X =>
      ∀ j k t, (X j k t).den ≤ d i ∧ |X j k t| ≤ b i := by
  refine (Small.finPi hr.bd (Small.finPi hr.bd (Small.finPi hn.bd
    (Small.rat hd.un_size.bd hb.leafCount)))).mono ?_
  intro i X h j k t
  exact ⟨(h j k t).1.trans (Nat.lt_size_self _).le,
    (h j k t).2.trans ((le_abs_self _).trans (rat_abs_lt_two_pow_leafCount _).le)⟩

set_option maxHeartbeats 2000000 in
theorem writtenImprovementOuterState_small {Γ : Ctx} {n r p Θ : Γ.ι → ℕ}
    {table : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {T : ∀ i, WrittenCovariance (n := n i) (r := r i)}
    {a₀ stop b : Γ.ι → ℚ} {d : Γ.ι → ℕ}
    {initial : ∀ i, WrittenNormalizedMajorant (n i) (r i)}
    (hn : PolyU Γ n) (hr : PolyU Γ r) (hp : Poly Γ p) (hΘ : Poly Γ Θ)
    (htable : Poly Γ table) (hT : Poly Γ T) (ha₀ : Poly Γ a₀) (hs : Poly Γ stop)
    (hi : Poly Γ initial) (hd : Poly Γ d) (hb : Poly Γ b) :
    Small Γ (fun i => WrittenNormalizedMajorant (n i) (r i)) fun i c =>
      WrittenImprovementOuterState (p i) (Θ i) (table i) (T i) (a₀ i) (stop i) (initial i) c ∧
      (∀ j k t, (c.1 j k t).den ≤ d i ∧ |c.1 j k t| ≤ b i) ∧
      (∀ j k t, |c.2.1 j k t| ≤ b i) := by
  let steps := fun i => periodImprovementScaleMeasure (initial i).2.2 (stop i)
  have hm : PolyU Γ steps := periodImprovementScaleMeasure_poly hi.snd.snd hs
  let Δ := Γ.ext (fun _ => ℕ) fun i k => k ≤ steps i
  have hk : PolyU Δ fun q => q.2.1 :=
    PolyU.of_bd Poly.var (hm.bd.weaken.of_le fun q => q.2.2)
  have prior := periodImprovementIterateScale_poly hΘ.weaken hi.snd.snd.weaken hk
  have current := periodImprovementIterateScale_poly hΘ.weaken hi.snd.snd.weaken hk.un_succ
  have raw := writtenImprovementRawScale_poly hΘ.weaken ha₀.weaken prior
  have grid := (Poly.const 3).nat_mul
    (periodNormalizeGrid_poly hn.weaken hr.weaken hp.weaken hT.weaken htable.weaken raw)
  have first := writtenImprovementMatrix_small (Γ := Δ) hn.weaken hr.weaken hd.weaken hb.weaken
  have second := writtenImprovementMatrix_small (Γ := Δ) hn.weaken hr.weaken grid hb.weaken
  refine (hi.small.or ((Small.nat_le hm.toPoly).bind (first.prod (second.prod current.small)))).mono ?_
  intro i c h
  rcases h.1 with eq | ⟨k, count, scale, den⟩
  · exact Or.inl eq
  · exact Or.inr ⟨k, (Nat.le_add_right k 1).trans ((Nat.le_add_right _ _).trans count), h.2.1, fun j l t => ⟨den j l t, h.2.2 j l t⟩, scale⟩

end PrimeFiltration.OneField
