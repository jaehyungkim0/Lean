import PrimeFiltration.SmoothTotientHermitianCoordinates
import QL.NumberField.Place.Above

namespace PrimeFiltration

open NumberField NumberField.IsCMField Complex QL Matrix
open scoped ComplexOrder

variable {L : Type} [Field L] [NumberField L] [IsCMField L]
    {ι : Type} [Fintype ι]

/-- Coordinates of a column vector in the basis consisting of one and the fourth root. -/
noncomputable def cmBlockVector (i : L) (x : ι → L) : ι ⊕ ι → maximalRealSubfield L :=
  Sum.elim (fun j => cmRealCoord (x j)) (fun j => cmRealCoord (-i*x j))

/-- Reassemble field coordinates by evaluating in the basis consisting of one and the fourth root. -/
noncomputable def cmFromBlocks (i : L) :
    (ι ⊕ ι → maximalRealSubfield L) →ₗ[maximalRealSubfield L] (ι → L) where
  toFun x j := (x (.inl j) : L) + i * (x (.inr j) : L)
  map_add' x y := by ext j; simp; ring
  map_smul' c x := by
    ext j
    change ↑(c * x (.inl j)) + i * ↑(c * x (.inr j)) = (c : L) * (_ + i * _)
    push_cast
    ring

omit [Fintype ι] in
theorem cmBlockVector_fromBlocks {i : L} (hi : i^2 = -1) (a : ι ⊕ ι → maximalRealSubfield L) :
    cmBlockVector i (cmFromBlocks i a) = a := by
  obtain ⟨w, hw, _⟩ := exists_oriented_embedding hi (Classical.arbitrary (L →+* ℂ))
  have real (u : maximalRealSubfield L) : (w (u : L)).im = 0 := by
    have eq := complexEmbedding_complexConj L w (u : L)
    rw [complexConj_apply_eq_self] at eq
    have im := congrArg Complex.im eq
    simp at im
    linarith
  funext j
  apply Subtype.ext
  apply w.injective
  cases j with
  | inl j =>
    change w (cmRealCoord ((a (.inl j) : L) + i * (a (.inr j) : L)) : L) = _
    rw [cmRealCoord_apply, map_add, map_mul, hw]
    apply Complex.ext <;> simp [real]
  | inr j =>
    change w (cmRealCoord (-i*((a (.inl j) : L) + i * (a (.inr j) : L))) : L) = _
    rw [cmRealCoord_apply, map_mul, map_neg, map_add, map_mul, hw]
    apply Complex.ext <;> simp [real]

/-- Restriction of scalars on the ambient column space as an explicit linear equivalence. -/
noncomputable def cmBlockEquiv {i : L} (hi : i^2 = -1) :
    (ι ⊕ ι → maximalRealSubfield L) ≃ₗ[maximalRealSubfield L] (ι → L) :=
  { cmFromBlocks i with
    invFun := cmBlockVector i
    left_inv := cmBlockVector_fromBlocks hi
    right_inv := fun x => funext fun j => cmRealCoord_reconstruct hi (x j) }

omit [Fintype ι] in
private theorem cmBlock_place {i : L} (v : maximalRealSubfield L →+* ℝ) (w : L →+* ℂ)
    (hw : w i = I) (above : ∀ a : maximalRealSubfield L, w a = (v a : ℂ)) (x : ι → L) :
    complexOfBlocks (atPlace v (cmBlockVector i x)) = atPlace w x := by
  funext j
  have part (a : L) : v (cmRealCoord a) = (w a).re :=
    Complex.ofReal_injective ((above _).symm.trans (cmRealCoord_apply _ _))
  apply Complex.ext <;> simp [atPlace, castVec, complexOfBlocks, cmBlockVector, part, hw, Complex.mul_re]

private theorem cmFieldForm_apply (w : L →+* ℂ) (G : Matrix ι ι L) (x y : ι → L) :
    w ((fun j => complexConj L (y j)) ⬝ᵥ G *ᵥ x) =
      star (atPlace w y) ⬝ᵥ (G.map w) *ᵥ atPlace w x := by
  rw [map_form]
  congr 1
  funext j
  exact complexEmbedding_complexConj L w (y j)

/-- The trace realification preserves the normalized Euclidean inner product for
every pair of vectors, including when some complex embeddings reverse the fourth root. -/
theorem cmBlockGram_inner {i : L} (hi : i^2 = -1) (G : Matrix ι ι L)
    (h : Metric L ι ℂ) (over : ∀ w, h.gram w = G.map w)
    (g : Metric (maximalRealSubfield L) (ι ⊕ ι) ℝ) (realOver : g.Over (cmBlockGram i G))
    (x y : ι → L) :
    g.inner (cmBlockVector i x) (cmBlockVector i y) = h.inner x y := by
  let E := maximalRealSubfield L
  let z := (fun j => complexConj L (y j)) ⬝ᵥ G *ᵥ x
  have atReal (v : E →+* ℝ) :
      g.bilinearAt v (cmBlockVector i x) (cmBlockVector i y) = v (cmRealCoord z) := by
    let : Algebra E ℂ := (Complex.ofRealHom.comp v).toAlgebra
    let f : L →ₐ[E] ℂ := IsAlgClosed.lift
    obtain ⟨w, hw, restrict⟩ := exists_oriented_embedding hi f.toRingHom
    have above (a : E) : w (a : L) = (v a : ℂ) := (restrict a).trans (f.commutes a)
    have matrix_eq : (cmBlockGram i G).map v = realBlockGram (G.map w) := by
      ext j k : 1
      apply Complex.ofReal_injective
      simpa only [Matrix.map_apply, above] using congrFun (congrFun (cmBlockGram_apply i w hw G) j) k
    rw [Metric.bilinearAt, Metric.form_eq, realOver, matrix_eq]
    change _ ⬝ᵥ (realBlockGram _ *ᵥ _) = _
    rw [show star (atPlace v (cmBlockVector i y)) = atPlace v (cmBlockVector i y) from rfl,
      realBlockGram_pair, cmBlock_place v w hw above, cmBlock_place v w hw above, ← cmFieldForm_apply]
    exact Complex.ofReal_injective ((cmRealCoord_apply w z).symm.trans (above _))
  have atComplex (w : Place L ℂ) :
      (h.bilinearAt w x y).re = realPlace (w.below E) (cmRealCoord z) := by
    rw [Metric.bilinearAt, Metric.form_eq, over, ← cmFieldForm_apply]
    apply Complex.ofReal_injective
    rw [coe_realPlace]
    exact (cmRealCoord_apply w z).symm
  simp only [Metric.inner, RCLike.re_to_real, RCLike.re_to_complex, atReal, atComplex]
  exact ((mean_below (E := L) (fun v : Place E ℂ => realPlace v (cmRealCoord z))).trans
    (mean_realPlace (fun v : Place E => v (cmRealCoord z)))).symm

end PrimeFiltration
