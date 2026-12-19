import PrimeFiltration.PrimePublicLattice

namespace PrimeFiltration

open NumberField Matrix Ideal

variable {K : Type} [Field K] {q d m : ℕ}

/-- Adjoin the sample as the column for the last coordinate of the embedding.
The embedded equation is `y - A x = z u`. -/
def primeDecoderMatrix (A : Matrix (Fin m) (Fin d) (PrimeResidue K q))
    (u : Fin m → PrimeResidue K q) : Matrix (Fin m) (Fin (d+1)) (PrimeResidue K q) :=
  fun i => Fin.lastCases (u i) (fun j => A i j)

def primeDecoderVector (x : Fin d → 𝓞 K) (y : Fin m → 𝓞 K) (z : 𝓞 K) :
    Fin (d+1) ⊕ Fin m → 𝓞 K :=
  Sum.elim (Fin.lastCases z x) y

/-- The congruence lattice used in the first (half-radius) decoder query. -/
def primeDecoderCarrier (A : Matrix (Fin m) (Fin d) (PrimeResidue K q))
    (u : Fin m → PrimeResidue K q) : Submodule (𝓞 K) (Fin (d+1) ⊕ Fin m → 𝓞 K) :=
  primePublicCarrier (primeDecoderMatrix A u)

theorem primeDecoderVector_mem {A : Matrix (Fin m) (Fin d) (PrimeResidue K q)}
    {u : Fin m → PrimeResidue K q} {x : Fin d → 𝓞 K} {y : Fin m → 𝓞 K} {z : 𝓞 K} :
    primeDecoderVector x y z ∈ primeDecoderCarrier A u ↔
      (fun i => primeReduce K q (y i)) - A *ᵥ (fun i => primeReduce K q (x i)) =
        primeReduce K q z • u := by
  rw [primeDecoderCarrier, mem_primePublicCarrier]
  rw [funext_iff, funext_iff]
  refine forall_congr' fun i => ?_
  simp only [primeDecoderMatrix, primeDecoderVector, Sum.elim_inl, Sum.elim_inr,
    mulVec, dotProduct, Fin.sum_univ_castSucc, Fin.lastCases_last, Fin.lastCases_castSucc,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [sub_eq_iff_eq_add, mul_comm (u i), add_comm]
  exact eq_comm

/-- Written graph coordinates, before embedding and weighting. Each lift of
a public coefficient gives the same carrier. -/
def primeGraphCoordinates (q : ℕ) (B : Matrix (Fin m) (Fin d) (𝓞 K)) :
    (Fin d ⊕ Fin m → 𝓞 K) →ₗ[𝓞 K] (Fin d ⊕ Fin m → 𝓞 K) where
  toFun x := Sum.elim (x ∘ Sum.inl) (B *ᵥ (x ∘ Sum.inl) + (q : 𝓞 K) • (x ∘ Sum.inr))
  map_add' x y := by
    funext i
    cases i with
    | inl i => rfl
    | inr i =>
      change (B *ᵥ ((x ∘ Sum.inl) + (y ∘ Sum.inl)) + (q : 𝓞 K) •
        ((x ∘ Sum.inr) + (y ∘ Sum.inr))) i = _
      rw [mulVec_add, smul_add]
      change (((B *ᵥ (x ∘ Sum.inl)) + (B *ᵥ (y ∘ Sum.inl))) +
        ((q : 𝓞 K) • (x ∘ Sum.inr) + (q : 𝓞 K) • (y ∘ Sum.inr))) i = _
      simp only [Pi.add_apply, Sum.elim_inr]
      abel
  map_smul' a x := by
    funext i
    cases i with
    | inl i => rfl
    | inr i =>
      change (B *ᵥ (a • (x ∘ Sum.inl)) + (q : 𝓞 K) • (a • (x ∘ Sum.inr))) i = _
      rw [mulVec_smul, smul_comm (q : 𝓞 K) a, ← smul_add]
      rfl

theorem primeGraphCoordinates_range {A : Matrix (Fin m) (Fin d) (PrimeResidue K q)}
    (B : Matrix (Fin m) (Fin d) (𝓞 K)) (hB : B.map (primeReduce K q) = A) :
    LinearMap.range (primeGraphCoordinates q B) = primePublicCarrier A := by
  have reduced (x : Fin d → 𝓞 K) :
      (fun i => primeReduce K q ((B *ᵥ x) i)) =
        A *ᵥ (fun j => primeReduce K q (x j)) := by
    funext i
    rw [← hB]
    simp [Matrix.mulVec, dotProduct, map_sum, map_mul]
  have zero : primeReduce K q (q : 𝓞 K) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (subset_span (Set.mem_singleton _))
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    rw [mem_primePublicCarrier]
    change A *ᵥ _ = fun i =>
      primeReduce K q ((B *ᵥ (x ∘ Sum.inl)) i + (q : 𝓞 K) * x (.inr i))
    simp only [map_add, map_mul, zero_mul, add_zero, zero]
    exact (reduced (x ∘ Sum.inl)).symm
  · intro h
    have equations : ∀ i, z (.inr i) - (B *ᵥ (z ∘ Sum.inl)) i ∈ span {(q : 𝓞 K)} := by
      intro i
      apply Ideal.Quotient.eq_zero_iff_mem.1
      rw [map_sub, sub_eq_zero]
      exact congrFun ((mem_primePublicCarrier.1 h).symm.trans (reduced _).symm) i
    choose y hy using fun i => (Ideal.mem_span_singleton.1 (equations i))
    refine ⟨Sum.elim (z ∘ Sum.inl) y, ?_⟩
    funext i
    cases i with
    | inl i => rfl
    | inr i =>
      change (B *ᵥ (z ∘ Sum.inl)) i + (q : 𝓞 K) * y i = z (.inr i)
      rw [← hy]
      abel

theorem primeGraphCoordinates_injective [CharZero K] (hq : q ≠ 0) (B : Matrix (Fin m) (Fin d) (𝓞 K)) :
    Function.Injective (primeGraphCoordinates q B) := by
  intro x y eq
  have left : x ∘ Sum.inl = y ∘ Sum.inl := funext fun i => congrFun eq (.inl i)
  funext i
  cases i with
  | inl i => exact congrFun left i
  | inr i =>
    have e := congrFun eq (.inr i)
    change (B *ᵥ (x ∘ Sum.inl)) i + (q : 𝓞 K) * x (.inr i) =
      (B *ᵥ (y ∘ Sum.inl)) i + (q : 𝓞 K) * y (.inr i) at e
    rw [left] at e
    exact mul_left_cancel₀ (Nat.cast_ne_zero.2 hq) (add_left_cancel e)

end PrimeFiltration
