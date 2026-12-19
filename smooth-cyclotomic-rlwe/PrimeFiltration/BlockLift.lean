import PrimeFiltration.TraceDual

/-! Orthogonality of a trace-dual pair across distinct embeddings, and the
resulting diagonal-block selection for a restricted form. -/

namespace PrimeFiltration

open Module
open scoped Classical

variable {L : Type*} [Field L] [NumberField L]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Each embedding of a basis pairs to 1 with its own dual row and to 0 with
every other embedding's dual row. The basis may be arbitrary. -/
theorem embeddingSelector (b : Basis ι ℚ L) (v w : L →ₐ[ℚ] ℂ) :
    ∑ i, v (b i) * w (b.traceDual i) = if v = w then 1 else 0 := by
  classical
  let A : Matrix ι (L →ₐ[ℚ] ℂ) ℂ := fun i σ => σ (b.traceDual i)
  let B : Matrix (L →ₐ[ℚ] ℂ) ι ℂ := fun σ i => σ (b i)
  have AB : A * B = 1 := by
    ext i j
    change (∑ σ : L →ₐ[ℚ] ℂ, σ (b.traceDual i) * σ (b j)) = _
    simp_rw [← map_mul]
    rw [← trace_eq_sum_embeddings, b.trace_traceDual_mul]
    by_cases h : i = j <;> simp [h, Ne.symm, Matrix.one_apply]
  let e : ι ≃ (L →ₐ[ℚ] ℂ) := Fintype.equivOfCardEq (by
    rw [AlgHom.card, Module.finrank_eq_card_basis b])
  have BA := (Matrix.mul_eq_one_comm_of_equiv e).mp AB
  change (B * A) v w = _
  rw [BA, Matrix.one_apply]

/-- On a matrix of arbitrary embedding blocks the lifted coefficient at v is
the diagonal coefficient. No orthogonality of the input matrix is assumed. -/
theorem diagonalBlock (b : Basis ι ℚ L) (M : (L →ₐ[ℚ] ℂ) → (L →ₐ[ℚ] ℂ) → ℂ)
    (v : L →ₐ[ℚ] ℂ) :
    (∑ w, (∑ i, v (b i) * w (b.traceDual i)) * M v w) = M v v := by
  classical
  simp [embeddingSelector]

/-- Double contraction of a matrix of embedding blocks against the basis and
its trace dual recovers the chosen block, including for off-diagonal inputs. -/
theorem selectBlock (b : Basis ι ℚ L) (M : (L →ₐ[ℚ] ℂ) → (L →ₐ[ℚ] ℂ) → ℂ)
    (v w : L →ₐ[ℚ] ℂ) :
    (∑ s, ∑ t, (∑ i, v (b i) * s (b.traceDual i)) *
      (∑ j, w (b j) * t (b.traceDual j)) * M s t) = M v w := by
  classical
  simp [embeddingSelector, ite_mul, mul_ite]

/-- For a rational basis giving integral coordinates on the integers of an
intermediate field, p times each dual basis vector is an algebraic integer. -/
theorem integralDualSelector {p : ℕ} [Fact p.Prime]
    {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
    {ζ : K} (hz : IsPrimitiveRoot ζ p) (F : IntermediateField ℚ K)
    (b : Basis ι ℚ F)
    (coordinates : ∀ x : F, IsIntegral ℤ x → ∀ i, IsIntegral ℤ (b.repr x i)) (i : ι) :
    IsIntegral ℤ ((p : F) * b.traceDual i) := by
  apply clearIntermediateTraceDual hz
  intro x hx
  have eval := b.traceDual.traceDual_repr_apply x i
  rw [b.traceDual_traceDual, Algebra.traceForm_apply, mul_comm] at eval
  exact eval ▸ coordinates x hx i

end PrimeFiltration
