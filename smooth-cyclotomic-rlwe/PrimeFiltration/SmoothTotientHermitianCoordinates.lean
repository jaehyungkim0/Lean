import PrimeFiltration.SmoothTotientHermitianGram

namespace PrimeFiltration

open NumberField NumberField.IsCMField Complex Algebra
open scoped ComplexOrder

variable {L : Type} [Field L] [NumberField L] [IsCMField L]

/-- Every conjugate pair admits an embedding carrying the selected fourth root to
the positive imaginary unit. The two embeddings agree on the maximal real subfield. -/
theorem exists_oriented_embedding {i : L} (hi : i^2 = -1) (v : L →+* ℂ) :
    ∃ w : L →+* ℂ, w i = I ∧ ∀ x : maximalRealSubfield L, w x = v x := by
  have sq : (v i)^2 = I^2 := by rw [← map_pow, hi]; simp
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with h | h
  · exact ⟨v, h, fun _ => rfl⟩
  · refine ⟨v.comp (complexConj L).toRingHom, ?_, ?_⟩
    · simp [h]
    · intro x
      change v (complexConj L x) = v x
      rw [complexConj_apply_eq_self]

/-- The real coordinate lies in the maximal real subfield before embedding. -/
noncomputable def cmRealCoord (x : L) : maximalRealSubfield L :=
  ⟨(x + complexConj L x)/2, (complexConj_eq_self_iff L _).mp (by simp [add_comm, map_ofNat])⟩

theorem cmRealCoord_apply (v : L →+* ℂ) (x : L) :
    v (cmRealCoord x : L) = ((v x).re : ℂ) := by
  change v ((x + complexConj L x)/2) = _
  rw [map_div₀, map_add, complexEmbedding_complexConj, map_ofNat, Complex.add_conj]
  push_cast
  ring

/-- The real coordinate is exactly half the relative trace for the quadratic CM extension. -/
theorem cmRealCoord_eq_half_trace (x : L) :
    cmRealCoord x = Algebra.trace (maximalRealSubfield L) L x / 2 := by
  classical
  let E := maximalRealSubfield L
  have pair : ({complexConj L, 1} : Finset (L ≃ₐ[E] L)) = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_univ, Fintype.card_eq_nat_card, IsGalois.card_aut_eq_finrank,
      IsQuadraticExtension.finrank_eq_two, Finset.card_pair (complexConj_ne_one L)]
  apply Subtype.ext
  change (x + complexConj L x) / 2 = algebraMap E L (Algebra.trace E L x / 2)
  rw [map_div₀, map_ofNat, trace_eq_sum_automorphisms, ← pair]
  rw [Finset.sum_pair (complexConj_ne_one L)]
  simp [add_comm]

/-- The real and imaginary coordinates with respect to the chosen fourth root
reconstruct every field element. -/
theorem cmRealCoord_reconstruct {i : L} (hi : i^2 = -1) (x : L) :
    (cmRealCoord x : L) + i * (cmRealCoord (-i*x) : L) = x := by
  obtain ⟨w, hw, _⟩ := exists_oriented_embedding hi (Classical.arbitrary (L →+* ℂ))
  apply w.injective
  rw [map_add, map_mul, cmRealCoord_apply, cmRealCoord_apply, map_mul, map_neg, hw]
  apply Complex.ext <;> simp [Complex.mul_re]

/-- The Gram matrix written over the maximal real subfield. -/
noncomputable def cmBlockGram {ι : Type*} (i : L) (G : Matrix ι ι L) :
    Matrix (ι ⊕ ι) (ι ⊕ ι) (maximalRealSubfield L) :=
  let A := G.map cmRealCoord
  let B := G.map fun g => cmRealCoord (-i*g)
  Matrix.fromBlocks A (-B) B A

/-- Evaluating the field-valued matrix at an oriented place gives the real Gram matrix. -/
theorem cmBlockGram_apply {ι : Type*} (i : L) (w : L →+* ℂ) (hw : w i = I)
    (G : Matrix ι ι L) :
    (cmBlockGram i G).map (fun x => w (x : L)) =
      (realBlockGram (G.map w)).map Complex.ofReal := by
  ext j k : 1
  cases j <;> cases k <;>
    simp [cmBlockGram, realBlockGram, Matrix.fromBlocks, Matrix.map_apply, cmRealCoord_apply,
      hw, Complex.mul_re]

/-- The field-valued block matrix is positive definite at every real place. -/
theorem cmBlockGram_totPos {ι : Type} [Fintype ι] {i : L} (hi : i^2 = -1)
    (G : Matrix ι ι L) (positive : ∀ w : L →+* ℂ, (G.map w).PosDef) :
    ∀ v : maximalRealSubfield L →+* ℝ, ((cmBlockGram i G).map v).PosDef := by
  intro v
  let : Algebra (maximalRealSubfield L) ℂ := (Complex.ofRealHom.comp v).toAlgebra
  let f : L →ₐ[maximalRealSubfield L] ℂ := IsAlgClosed.lift
  obtain ⟨w, hw, restrict⟩ := exists_oriented_embedding hi f.toRingHom
  have above (a : maximalRealSubfield L) : w (a : L) = (v a : ℂ) :=
    (restrict a).trans (f.commutes a)
  have matrix_eq : (cmBlockGram i G).map v = realBlockGram (G.map w) := by
    ext j k : 1
    apply Complex.ofReal_injective
    simpa only [Matrix.map_apply, above] using congrFun (congrFun (cmBlockGram_apply i w hw G) j) k
  rw [matrix_eq]
  exact realBlockGram_posDef (positive w)

end PrimeFiltration
