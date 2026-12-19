import SubexponentialFiltration.BinaryStateSize
import SubexponentialFiltration.BinaryPassCost

namespace SubexponentialFiltration

open QL QL.P01 QL.Shape PrimeFiltration OneField

/-- Retain the initial entries and the bounded normalized rows, allowing
both insertion of a new tensor degree and replacement by descent. -/
theorem binaryHistory_small {Γ : Ctx} {n : Γ.ι → ℕ} {indices : Γ.ι → List ℕ}
    {initial : ∀ i, BinaryRows (n i)} {degree : Γ.ι → ℕ → ℕ}
    {P : ∀ i j, StoredRow (n i) (degree i j) → Prop}
    (hl : Poly Γ indices) (hi : Poly Γ initial) :
    let Δ := Γ.ext (fun _ => ℕ) (fun i j => j ∈ indices i)
    Poly Δ (fun p => degree p.1 p.2.1) →
    Small Δ (fun p => StoredRow (n p.1) (degree p.1 p.2.1)) (fun p => P p.1 p.2.1) →
    Small Γ (fun i => BinaryRows (n i)) (fun i rows =>
      rows.length ≤ (initial i).length + (indices i).length ∧
      ∀ a ∈ rows, a ∈ initial i ∨ ∃ j ∈ indices i, ∃ v, P i j v ∧ a = ⟨degree i j,v⟩) := by
  intro Δ hd small
  let α (i : Γ.ι) (j : ℕ) := StoredRow (n i) (degree i j)
  let β (i : Γ.ι) (j : ℕ) := StoredRow (n i) j
  let seen (i : Γ.ι) (entry : Σ j, α i j) := entry.1 ∈ indices i ∧ P i entry.1 entry.2
  let F (i : Γ.ι) (entry : Σ j, α i j) : Σ k, β i k := ⟨degree i entry.1,entry.2⟩
  have within : Small Γ (fun _ => ℕ) (fun i j => j ∈ indices i) :=
    .of_le hl.leafCount fun _ _ => leafCount_le_of_mem
  have pairs : Small Γ (fun i => Σ j, α i j) seen := within.sigma small
  let Ω := Γ.ext (fun i => Σ j, α i j) seen
  have arg : Poly Ω (fun i => i.2.1) := Poly.var
  have addr : Poly Ω (fun i => degree i.1 i.2.1.1) :=
    hd.le (Ctx.Le.refl.ext.cut arg.sigma_fst (fun i => i.2.2.1))
  have retag : Poly Ω (fun i => F i.1 i.2.1) :=
    Poly.sigma_mk (Γ := Ω) (τ := fun i k => β i.1 k) addr arg.sigma_snd
  have known : Small Γ (fun i => Σ k, β i k) (fun i a => a ∈ initial i) :=
    .of_le hi.leafCount fun _ _ => leafCount_le_of_mem
  refine ((known.or (pairs.image (f := F) retag)).list (hi.un_length.bd.add hl.un_length.bd)).mono ?_
  intro i rows h
  refine ⟨h.1,?_⟩
  intro a ha
  rcases h.2 a ha with known | generated
  · exact .inl known
  · obtain ⟨j,p,eq⟩ := generated
    obtain ⟨v,hv,eq⟩ := eq
    exact .inr ⟨⟨j,v⟩,⟨p,hv⟩,eq⟩

end SubexponentialFiltration
