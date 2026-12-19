import PrimeFiltration.SmoothTotientDescent
import Mathlib.NumberTheory.NumberField.CMField

namespace PrimeFiltration

open NumberField Module Algebra

/-- In a quadratic extension of a totally real field, a square root of minus one
generates the full extension. -/
theorem adjoin_sqrt_neg_one_of_quadratic (E L : Type) [Field E] [NumberField E]
    [IsTotallyReal E] [Field L] [Algebra E L] [IsQuadraticExtension E L]
    {a : L} (sq : a^2 = -1) : Algebra.adjoin E {a} = ⊤ := by
  have simple := IntermediateField.isSimpleOrder_of_finrank_prime E L
    (IsQuadraticExtension.finrank_eq_two E L ▸ Nat.prime_two)
  rcases simple.eq_bot_or_eq_top (IntermediateField.adjoin E {a}) with bot | top
  · exfalso
    have h := IntermediateField.subset_adjoin E ({a} : Set L) (Set.mem_singleton a)
    rw [bot] at h
    obtain ⟨x, rfl⟩ := IntermediateField.mem_bot.mp h
    have negative : x^2 = -1 := (algebraMap E L).injective (by simpa using sq)
    let v : QL.Place E := Classical.arbitrary _
    have eq := congrArg v negative
    simp only [map_pow, map_neg, map_one] at eq
    nlinarith [sq_nonneg (v x)]
  · rw [← IntermediateField.adjoin_toSubalgebra (F := E) {a}, top]
    rfl

/-- A subfield of an abelian extension containing a primitive fourth root of unity
is CM and hence quadratic over its maximal real subfield. -/
theorem isCMField_of_primitive_fourth_root {L : Type} [Field L] [NumberField L]
    [IsAbelianGalois ℚ L] {a : L} (root : IsPrimitiveRoot a 4) : IsCMField L := by
  let A := IntermediateField.adjoin ℚ {a}
  let : IsCyclotomicExtension {4} ℚ A := root.intermediateField_adjoin_isCyclotomicExtension ℚ
  let : IsTotallyComplex A := IsCyclotomicExtension.Rat.isTotallyComplex A (by decide : 2 < 4)
  let : IsTotallyComplex L := isTotallyComplex_of_algebra A L
  infer_instance

/-- A span over the smaller field is already a vector space over the larger field
when multiplication by an algebra generator preserves the generating set. -/
theorem span_eq_of_generator_stable {E L V : Type*} [Field E] [Field L] [Algebra E L]
    [AddCommGroup V] [Module L V] [Module E V] [IsScalarTower E L V]
    (a : L) (gen : Algebra.adjoin E {a} = ⊤) (S : Set V)
    (stable : ∀ x ∈ S, a • x ∈ S) :
    Submodule.span E S = (Submodule.span L S).restrictScalars E := by
  let W := Submodule.span E S
  let A : Subalgebra E L :=
    { carrier := {c | ∀ x ∈ W, c • x ∈ W}
      zero_mem' := fun x _ => by simp
      one_mem' := fun x hx => by simpa using hx
      add_mem' := fun {u v} hu hv x hx => by simpa [add_smul] using W.add_mem (hu x hx) (hv x hx)
      mul_mem' := fun {u v} hu hv x hx => by simpa [mul_smul] using hu _ (hv x hx)
      algebraMap_mem' := fun c x hx => by simpa only [algebraMap_smul] using W.smul_mem c hx }
  have ha : a ∈ A := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span (stable x hx)
    | zero => simp
    | add x y _ _ hx hy => simpa [smul_add] using W.add_mem hx hy
    | smul c x _ hx => simpa only [smul_comm a c] using W.smul_mem c hx
  have top : ⊤ ≤ A := gen ▸ Algebra.adjoin_le (Set.singleton_subset_iff.mpr ha)
  refine le_antisymm (Submodule.span_le_restrictScalars E L S) ?_
  intro x hx
  change x ∈ Submodule.span L S at hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact W.zero_mem
  | add x y _ _ hx hy => exact W.add_mem hx hy
  | smul c x _ hx => exact (show c ∈ A from top trivial) x hx

/-- A saturated term stable under multiplication by an algebra generator descends
through restriction of scalars. In realification the generator is a fourth root of unity.
Only the field generation hypothesis is needed for this step. -/
theorem saturatedModule_of_generator_stable {E L : Type} [Field E] [NumberField E]
    [Field L] [NumberField L] [Algebra E L] {ι : Type}
    (a : L) (gen : Algebra.adjoin E {a} = ⊤)
    (U : Submodule (𝓞 L) (ι → L)) (W : Submodule (𝓞 E) (ι → L))
    (le : (W : Set (ι → L)) ⊆ U)
    (saturated : ∀ x ∈ U, x ∈ Submodule.span E (W : Set (ι → L)) → x ∈ W)
    (stable : ∀ x ∈ W, a • x ∈ W) :
    ∃! Y : Submodule (𝓞 L) (ι → L),
      Y.restrictScalars (𝓞 E) = W ∧
      ∀ x ∈ U, x ∈ Submodule.span L (Y : Set (ι → L)) → x ∈ Y := by
  let V := Submodule.span L (W : Set (ι → L))
  let Y := U ⊓ V.restrictScalars (𝓞 L)
  have eq : Y.restrictScalars (𝓞 E) = W := by
    ext x
    constructor
    · intro ⟨u, v⟩
      apply saturated x u
      rw [span_eq_of_generator_stable a gen _ stable]
      exact v
    · exact fun hx => ⟨le hx, Submodule.subset_span hx⟩
  refine ⟨Y, ⟨eq, ?_⟩, ?_⟩
  · intro x ux vx
    exact ⟨ux, (Submodule.span_le.mpr fun _ h => h.2 : Submodule.span L (Y : Set _) ≤ V) vx⟩
  · intro Z hZ
    ext x
    exact SetLike.ext_iff.mp (hZ.1.trans eq.symm) x

theorem saturatedTerm_of_generator_stable {E L : Type} [Field E] [NumberField E]
    [Field L] [NumberField L] [Algebra E L] {r : ℕ}
    (a : L) (gen : Algebra.adjoin E {a} = ⊤)
    (U : Submodule (𝓞 L) (Fin r → L)) (W : Submodule (𝓞 E) (Fin r → L))
    (le : (W : Set (Fin r → L)) ⊆ U)
    (saturated : ∀ x ∈ U, x ∈ Submodule.span E (W : Set (Fin r → L)) → x ∈ W)
    (stable : ∀ x ∈ W, a • x ∈ W) :
    ∃! Y : Submodule (𝓞 L) (Fin r → L),
      Y.restrictScalars (𝓞 E) = W ∧
      ∀ x ∈ U, x ∈ Submodule.span L (Y : Set (Fin r → L)) → x ∈ Y :=
  saturatedModule_of_generator_stable a gen U W le saturated stable

/-- A rank- and degree-preserving symmetry fixes each term individually. -/
theorem canonicalTerm_fixed_of_degree_symmetry {α : Type} [Lattice α] [BoundedOrder α]
    (D : QL.Degree α) (f : α → α) (rank : ∀ w, D.rk (f w) = D.rk w)
    (degree : ∀ w, D.deg (f w) = D.deg w) {w : α} (term : D.IsTerm w) : f w = w := by
  obtain ⟨t, rfl⟩ := term
  apply D.eq_of_le_of_rk_eq _ (rank _)
  apply D.le_ge_of_deg_sub_eq
  rw [rank, degree]

/-- Under quadratic restriction of scalars the rank doubles and the degree
acquires a term linear in rank. If all real canonical terms descend, these
two identities identify the entire filtration at the translated slopes. -/
theorem canonicalTerm_quadratic_restriction {α β : Type} [Lattice α] [BoundedOrder α]
    [Lattice β] [BoundedOrder β] (D : QL.Degree α) (E : QL.Degree β)
    (res : α ↪o β) (c : ℝ) (rank : ∀ w, E.rk (res w) = 2 * D.rk w)
    (degree : ∀ w, E.deg (res w) = 2 * (D.deg w + c * D.rk w))
    (descend : ∀ v, E.IsTerm v → v ∈ Set.range res) (t : ℝ) :
    res (D.ge t) = E.ge (t + c) := by
  obtain ⟨w, hw⟩ := descend _ ⟨_, rfl⟩
  have value (a : α) :
      E.deg (res a) - (t + c) * E.rk (res a) = 2 * (D.deg a - t * D.rk a) := by
    rw [degree, rank]
    push_cast
    ring
  have upper := E.deg_sub_le_ge (t + c) (res (D.ge t))
  rw [← hw, value, value] at upper
  have lower := D.deg_sub_le_ge t w
  have inclusion : w ≤ D.ge t := D.le_ge_of_deg_sub_eq (by linarith)
  apply le_antisymm
  · apply E.le_ge_of_deg_sub_eq
    rw [← hw, value, value]
    linarith
  · exact hw ▸ res.monotone inclusion

end PrimeFiltration
