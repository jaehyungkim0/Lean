import PrimeFiltration.PeriodImprovementTrialCost
import PrimeFiltration.PeriodImprovementHistoryInvariant

namespace PrimeFiltration.OneField

open QL QL.P01 Matrix

/-- An equation from one accepted-reduction sample and a slope response
within the fixed plane answer code bound. -/
def writtenImprovementEquationPossible {n r : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (χ : Fin r → Fin n → ℚ) (Θ power : ℕ) (P : WrittenImprovementSample n r → Prop)
    (F : Fin r → Fin n → ℚ) : Prop :=
  ∃ S, P S ∧ ∃ z : Fin n → ℚ, writtenPlaneAnswers n power
    (writtenImprovementPlaneQuery Θ S.2.2) (.inr z) ∧
    F = writtenImprovementEquation T S.1 χ z

theorem writtenImprovementEquation_small {Γ : Ctx} {n r Θ : Γ.ι → ℕ} (power : ℕ)
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {χ : ∀ i, Fin (r i) → Fin (n i) → ℚ} {P : ∀ i, WrittenImprovementSample (n i) (r i) → Prop}
    (hn : PolyU Γ n) (hr : PolyU Γ r) (hT : Poly Γ T) (hχ : Poly Γ χ) (hΘ : Poly Γ Θ)
    (samples : Small Γ (fun i => WrittenImprovementSample (n i) (r i)) P) :
    Small Γ (fun i => Fin (r i) → Fin (n i) → ℚ)
      (fun i => writtenImprovementEquationPossible (T i) (χ i) (Θ i) power (P i)) := by
  let Δ := Γ.ext (fun i => WrittenImprovementSample (n i) (r i)) P
  let query (i : Δ.ι) := writtenImprovementPlaneQuery (Θ i.1) i.2.1.2.2
  let bound (i : Δ.ι) (z : Fin (n i.1) → ℚ) :=
    writtenPlaneAnswers (n i.1) power (query i) (Sum.inr z)
  have q : Poly Δ query := writtenImprovementPlaneQuery_poly hΘ.weaken Poly.var.snd.snd
  have slopes : Small Δ (fun i => Fin (n i.1) → ℚ) bound :=
    Small.of_le (((PBd.const 1).add q.leafCount).pow power) fun i z good => by
      have zle : leafCount z ≤ leafCount (Sum.inr z : WrittenPlaneReply (n i.1)) := by
        simp only [leafCount, enc_inr, BinaryTree.size_cons, BinaryTree.size_nil]
        omega
      exact zle.trans good
  let Ω := Δ.ext (fun i => Fin (n i.1) → ℚ) bound
  have z : Poly Ω fun i => i.2.1 := Poly.var
  have S : Poly Ω fun i => i.1.2.1 := Poly.var.weaken
  have equation : Poly Ω fun i =>
      writtenImprovementEquation (T i.1.1) i.1.2.1.1 (χ i.1.1) i.2.1 :=
    periodWrittenVectorSub_poly hn.weaken.weaken hr.weaken.weaken S.fst
      (periodWrittenFieldScale_poly hr.weaken.weaken hT.weaken.weaken z hχ.weaken.weaken)
  have one : Small Δ (fun i => Fin (r i.1) → Fin (n i.1) → ℚ) (fun i F =>
      ∃ z, bound i z ∧ F = writtenImprovementEquation (T i.1) i.2.1.1 (χ i.1) z) := slopes.image equation
  exact (samples.bind one).mono fun _ _ ⟨S,hS,z,hz,eq⟩ => ⟨S,hS,z,hz,eq⟩

end PrimeFiltration.OneField
