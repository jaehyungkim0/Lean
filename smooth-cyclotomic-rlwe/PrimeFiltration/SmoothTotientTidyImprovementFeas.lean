import PrimeFiltration.SmoothTotientTidyImprovement
import QL.Run.Short.Subst

namespace PrimeFiltration

open QL QL.P01 QL.Shape QL.Approx Matrix Module NumberField OneField

set_option maxHeartbeats 2400000 in
/-- The saturation witness is proof-only. The encoded reply runs the
dyadic reset on a majorant and preserves the raw group on the other branch. -/
theorem smoothTidyImprovementRetry_feas {Γ : Ctx} {p n δ : Γ.ι → ℕ}
    {F : Γ.ι → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)]
    {θ : ∀ i, Basis (Fin (n i)) ℚ (F i)} {U : ∀ i, HermitianLattice (F i) (Fin (δ i))}
    {ν : ∀ i, Shape (δ i)} {x : ∀ i, WrittenLattice (n i) (δ i)}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {one : ∀ i, Fin (n i) → ℚ}
    {ans : ∀ i, AllowedAnswers (WrittenImprovementSig (n i))}
    {raw : ∀ i, Alg (WrittenImprovementSig (n i))
      (Option (WrittenImprovementOutput (n i) (writtenShapeRank (ν i)) (δ i)))}
    (hn : PolyU Γ n) (hδ : PolyU Γ δ) (hp : Poly Γ p) (frame : Flags Γ ν)
    (hT : Poly Γ T) (ho : Poly Γ one) (hx : Poly Γ x)
    (cost : Feas Γ ans raw)
    (cert : ∀ i Y, (raw i).Out (ans i) (some (.inr Y)) →
      ∃ W : (U i).Saturated, Y.map (periodReadTableau (θ i) (Equiv.refl _)) = W.1.restrictScalars ℤ) :
    Feas Γ ans fun i => Alg.retry ((raw i).bind fun a => Alg.step []
      (a.bind (smoothTidyImprovementReply (θ i) (U i) (p i) (T i) (one i) (x i) (ν i)))) := by
  let M i := WrittenNormalizedMajorant (n i) (writtenShapeRank (ν i))
  let G i := Submodule ℤ (Fin (δ i) → Fin (n i) → ℚ)
  let Δ := Γ.ext (fun i => Option (M i ⊕ G i)) fun i => (raw i).Out (ans i)
  let a : ∀ u : Δ.ι, Option (M u.1 ⊕ G u.1) := fun u => u.2.1
  let normalize i := tableWeylDyadicNormalize (p i) (T i) (one i) (x i) (ν i)
  have hcode : Poly Δ fun u => (a u).map (Sum.map (normalize u.1) id) := by
    have ha : Poly Δ a := Poly.var
    let E := Δ.ext (fun u => M u.1 ⊕ G u.1) fun u z => a u = some z
    have hSome : Poly E fun v => some (Sum.map (normalize v.1.1) id v.2.1) := by
      have hv : Poly E fun v => v.2.1 := Poly.var
      apply Poly.some
      refine (Poly.sumCases (f := fun (v : E.ι) m => (.inl (normalize v.1.1 m) : M v.1.1 ⊕ G v.1.1))
        (g := fun _ Y => .inr Y) hv ?_ (Poly.inr Poly.var)).congr ?_
      · exact Poly.inl (tableWeylDyadicNormalize_poly hn.weaken.weaken.weaken
          hδ.weaken.weaken.weaken hp.weaken.weaken.weaken frame.weaken.weaken.weaken
          hT.weaken.weaken.weaken ho.weaken.weaken.weaken hx.weaken.weaken.weaken Poly.var)
      · rintro ⟨_, (m|Y), _⟩ <;> rfl
    exact (Poly.optionCases ha Poly.none hSome).congr fun u => by cases a u <;> rfl
  refine (cost.bind (Feas.step [] (hcode.of_enc ?_))).retry
  rintro ⟨i,o,out⟩
  cases o with
  | none => rfl
  | some o =>
    cases o with
    | inl m => rfl
    | inr Y =>
      have h := cert i Y out
      change enc (some (Sum.inr (α := M i) Y)) =
        enc ((some (.inr Y)).bind (smoothTidyImprovementReply (θ i) (U i) (p i) (T i) (one i) (x i) (ν i)))
      unfold smoothTidyImprovementReply
      simp only [Option.bind_some, periodSchedulerImprovementReply_certified (θ i) (U i) ⟨Y,h⟩]
      rfl

end PrimeFiltration
