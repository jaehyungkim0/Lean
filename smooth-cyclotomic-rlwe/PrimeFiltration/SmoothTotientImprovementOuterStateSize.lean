import PrimeFiltration.TableImprovementNormalize
import PrimeFiltration.PeriodImprovementOuterStateSize

namespace PrimeFiltration

open QL Matrix OneField

/-- A noninitial outer state is at an exact iterate and its comparison
metric has denominators on the grid computed at the preceding scale. -/
def SmoothTotientImprovementOuterState {n r : ℕ} (p Θ : ℕ)
    (table : Fin n → Fin n → Fin n → ℚ) (T : WrittenCovariance (n := n) (r := r))
    (a₀ stop : ℚ) (initial c : WrittenNormalizedMajorant n r) : Prop :=
  c = initial ∨ ∃ k,
    k + 1 + periodImprovementScaleMeasure c.2.2 stop ≤ periodImprovementScaleMeasure initial.2.2 stop ∧
    c.2.2 = periodImprovementIterateScale Θ initial.2.2 (k+1) ∧
    ∀ i j t, (c.2.1 i j t).den ≤ 3*tableNormalizeGrid p table T
      (writtenImprovementRawScale Θ a₀ (periodImprovementIterateScale Θ initial.2.2 k))

set_option maxHeartbeats 2000000 in
theorem smoothTotientImprovementOuterState_small {Γ : Ctx} {n r p Θ : Γ.ι → ℕ}
    {table : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {T : ∀ i, WrittenCovariance (n := n i) (r := r i)}
    {a₀ stop b : Γ.ι → ℚ} {d : Γ.ι → ℕ}
    {initial : ∀ i, WrittenNormalizedMajorant (n i) (r i)}
    (hn : PolyU Γ n) (hr : PolyU Γ r) (hp : Poly Γ p) (hΘ : Poly Γ Θ)
    (htable : Poly Γ table) (hT : Poly Γ T) (ha₀ : Poly Γ a₀) (hs : Poly Γ stop)
    (hi : Poly Γ initial) (hd : Poly Γ d) (hb : Poly Γ b) :
    Small Γ (fun i => WrittenNormalizedMajorant (n i) (r i)) fun i c =>
      SmoothTotientImprovementOuterState (p i) (Θ i) (table i) (T i) (a₀ i) (stop i) (initial i) c ∧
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
    (tableNormalizeGrid_poly hn.weaken hr.weaken hp.weaken hT.weaken htable.weaken raw)
  have first := writtenImprovementMatrix_small (Γ := Δ) hn.weaken hr.weaken hd.weaken hb.weaken
  have second := writtenImprovementMatrix_small (Γ := Δ) hn.weaken hr.weaken grid hb.weaken
  refine (hi.small.or ((Small.nat_le hm.toPoly).bind (first.prod (second.prod current.small)))).mono ?_
  intro i c h
  rcases h.1 with eq | ⟨k, count, scale, den⟩
  · exact Or.inl eq
  · exact Or.inr ⟨k, (Nat.le_add_right k 1).trans ((Nat.le_add_right _ _).trans count), h.2.1, fun j l t => ⟨den j l t, h.2.2 j l t⟩, scale⟩

end PrimeFiltration
