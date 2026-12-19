import QL.Data.ZModule.Subgroup
import QL.LinAlg.Canonical.Solve

namespace PrimeFiltration

open QL

section

variable {V U : Type} [AddCommGroup V] [AddCommGroup U]

/-- Solve the projected integer system of one term and verify the solution. -/
noncomputable def primeDecoderReadTerm (f : V →ₗ[ℤ] U) (u : U) (rows : List V) : Option V := by
  classical
  let g : Fin rows.length → V := rows.get
  let z := latticePoint g (intSolve (f ∘ g) u)
  exact if f z = u then some z else none

/-- Read the first term whose projection contains the target. Since the
canonical terms are nested, this avoids a numerical slope comparison. -/
noncomputable def primeDecoderReadChain (f : V →ₗ[ℤ] U) (u : U) (rows : List (List V)) : Option V :=
  rows.findSome? (primeDecoderReadTerm f u)

private theorem primeDecoderReadTerm_some (f : V →ₗ[ℤ] U) (u : U) (rows : List V) {z : V}
    (eq : primeDecoderReadTerm f u rows = some z) :
    z ∈ Submodule.span ℤ (Set.range rows.get) ∧ f z = u := by
  classical
  unfold primeDecoderReadTerm at eq
  dsimp only at eq
  split_ifs at eq with solved
  · obtain rfl := Option.some.inj eq
    exact ⟨mem_span_iff_latticePoint.2 ⟨_,rfl⟩,solved⟩

private theorem primeDecoderReadTerm_exists (f : V →ₗ[ℤ] U) (u : U) (rows : List V)
    {x : V} (hx : x ∈ Submodule.span ℤ (Set.range rows.get)) (eqX : f x = u) :
    ∃ z, primeDecoderReadTerm f u rows = some z := by
  classical
  have hu : u ∈ Submodule.span ℤ (Set.range (f ∘ rows.get)) := by
    rw [← eqX, Set.range_comp, ← Submodule.map_span]
    exact Submodule.mem_map_of_mem (f := f) hx
  have eq := latticePoint_intSolve hu
  have map : f (latticePoint rows.get (intSolve (f ∘ rows.get) u)) = u := by
    simpa only [latticePoint_apply,map_sum,map_zsmul,Function.comp_apply] using eq
  refine ⟨latticePoint rows.get (intSolve (f ∘ rows.get) u),?_⟩
  simp [primeDecoderReadTerm, map]

/-- A cutoff containing a unique lift makes the first solvable projected
system return exactly that lift. -/
theorem primeDecoderReadChain_eq_some (f : V →ₗ[ℤ] U) (u : U)
    {rows : List (List V)} {terms : List (Submodule ℤ V)}
    (gen : List.Forall₂ (fun row term => Submodule.span ℤ (Set.range row.get) = term) rows terms)
    (nested : terms.Pairwise (· ≤ ·))
    {W : Submodule ℤ V} (mem : W ∈ terms)
    {x : V} (hx : x ∈ W) (eqX : f x = u)
    (unique : ∀ y ∈ W, f y = u → y = x) :
    primeDecoderReadChain f u rows = some x := by
  induction gen with
  | nil => simp at mem
  | @cons row term rest terms hd tl ih =>
    rw [primeDecoderReadChain, List.findSome?_cons]
    rcases List.mem_cons.1 mem with rfl | ht
    · obtain ⟨y,hy⟩ := primeDecoderReadTerm_exists f u row (hd.symm ▸ hx) eqX
      have hy' := primeDecoderReadTerm_some f u row hy
      rw [hy, unique y (hd ▸ hy'.1) hy'.2]
    · have sub : term ≤ W := (List.pairwise_cons.1 nested).1 _ ht
      cases he : primeDecoderReadTerm f u row with
      | none => exact ih nested.tail ht
      | some y =>
        have hy := primeDecoderReadTerm_some f u row he
        exact congrArg some (unique y (sub (hd ▸ hy.1)) hy.2)

end

end PrimeFiltration
