import PrimeFiltration.PrimeDecoderCarrier
import QLStatement.Base.Number.Modules

namespace PrimeFiltration

open QL NumberField Matrix Module

variable {F : Type} [Field F] [NumberField F] {q d t r : ℕ}

/-- Embed integral graph coordinates into the field coordinates of a filtration query. -/
def recoveryGraphEmbedding (e : Fin r ≃ Fin d ⊕ Fin t) :
    (Fin d ⊕ Fin t → 𝓞 F) →ₗ[𝓞 F] (Fin r → F) where
  toFun z i := z (e i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [NumberField F] in
theorem recoveryGraphEmbedding_injective (e : Fin r ≃ Fin d ⊕ Fin t) :
    Function.Injective (recoveryGraphEmbedding (F := F) e) := by
  intro x y eq
  funext j
  have h := congrFun eq (e.symm j)
  change (x (e (e.symm j)) : F) = (y (e (e.symm j)) : F) at h
  simpa using h

open scoped ComplexOrder in
/-- The metric on a recovery query is specified by positive rational squared
coordinate weights, in the degree-normalized trace convention. -/
def recoveryWeightMetric (weights : Fin r → ℚ) (pos : ∀ i, 0 < weights i) :
    Metric F (Fin r) ℂ where
  gram _ := diagonal (fun i => (weights i : ℂ))
  posDef _ := Matrix.posDef_diagonal_iff.mpr fun i => by
    rw [← Complex.ofReal_ratCast]
    exact Complex.zero_lt_real.mpr (by exact_mod_cast pos i)
  gram_star _ := (diagonal_transpose _).symm

omit [NumberField F] in
theorem recoveryWeightMetric_gram (weights : Fin r → ℚ) (pos : ∀ i, 0 < weights i)
    (v : Place F ℂ) :
    (recoveryWeightMetric weights pos).gram v =
      (diagonal (fun i => (weights i : F))).map v := by
  ext i j
  by_cases h : i = j <;> simp [recoveryWeightMetric, h]

/-- The homogeneous query is a graph over the residue ring. Appending the
sample column via `primeDecoderMatrix` gives the augmented query. -/
def recoveryGraphLattice (A : Matrix (Fin t) (Fin d) (PrimeResidue F q))
    (e : Fin r ≃ Fin d ⊕ Fin t) (metric : Metric F (Fin r) ℂ) :
    HermitianLattice F (Fin r) ℂ where
  carrierModule := (primePublicCarrier A).map (recoveryGraphEmbedding e)
  finitelyGenerated := Submodule.FG.of_finite
  metric := metric

/-- The graph lattice is full because it contains `q` times each unit vector. -/
theorem recoveryGraphLattice_full (A : Matrix (Fin t) (Fin d) (PrimeResidue F q))
    (e : Fin r ≃ Fin d ⊕ Fin t) (metric : Metric F (Fin r) ℂ) (hq : q ≠ 0) :
    (recoveryGraphLattice A e metric).Full := by
  classical
  apply HermitianLattice.full_of_single
  intro i
  refine ⟨(q : F), Nat.cast_ne_zero.mpr hq, ?_⟩
  let x : Fin d ⊕ Fin t → 𝓞 F := Pi.single (e i) (q : 𝓞 F)
  have zero : primeReduce F q (q : 𝓞 F) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  have x0 (j) : primeReduce F q (x j) = 0 := by
    by_cases eq : e i = j
    · simpa [x, ← eq] using zero
    · simp [x, Pi.single_eq_of_ne (Ne.symm eq)]
  refine ⟨x, mem_primePublicCarrier.mpr (by simp only [x0]; exact mulVec_zero _), ?_⟩
  ext j
  change (x (e j) : F) = (Pi.single i (q : F) : Fin r → F) j
  by_cases eq : i = j
  · subst j
    simp [x]
  · have ne : e j ≠ e i := fun h => eq (e.injective h.symm)
    simp [x, Pi.single_eq_of_ne ne, Pi.single_eq_of_ne (Ne.symm eq)]

/-- A lift of the public matrix gives the block-triangular integer basis
map used for both queries. Its image is the same lattice for every lift. -/
noncomputable def recoveryGraphBasis
    (A : Matrix (Fin t) (Fin d) (PrimeResidue F q)) (B : Matrix (Fin t) (Fin d) (𝓞 F))
    (hB : B.map (primeReduce F q) = A)
    (e : Fin r ≃ Fin d ⊕ Fin t) (metric : Metric F (Fin r) ℂ) (hq : q ≠ 0) :
    Basis (Fin (finrank ℤ (Fin d ⊕ Fin t → 𝓞 F))) ℤ
      ((recoveryGraphLattice A e metric).carrierModule.restrictScalars ℤ) := by
  let f := (recoveryGraphEmbedding e).comp (primeGraphCoordinates q B)
  have inj : Function.Injective f :=
    (recoveryGraphEmbedding_injective e).comp (primeGraphCoordinates_injective hq B)
  have ran : LinearMap.range f = (recoveryGraphLattice A e metric).carrierModule := by
    rw [LinearMap.range_comp, primeGraphCoordinates_range B hB]
    rfl
  let forward := (LinearEquiv.ofInjective f inj).trans (LinearEquiv.ofEq _ _ ran)
  exact (finBasis ℤ _).map (forward.restrictScalars ℤ)

/-- Use the chosen integral basis in each input coordinate of the graph map. -/
noncomputable def recoveryGraphBasisFrom {l : ℕ}
    (basis : Basis (Fin l) ℤ (𝓞 F))
    (A : Matrix (Fin t) (Fin d) (PrimeResidue F q)) (B : Matrix (Fin t) (Fin d) (𝓞 F))
    (hB : B.map (primeReduce F q) = A)
    (e : Fin r ≃ Fin d ⊕ Fin t) (metric : Metric F (Fin r) ℂ) (hq : q ≠ 0) :
    Basis ((Fin d ⊕ Fin t) × Fin l) ℤ (recoveryGraphLattice A e metric).carrierModule := by
  let f := (recoveryGraphEmbedding e).comp (primeGraphCoordinates q B)
  have inj : Function.Injective f :=
    (recoveryGraphEmbedding_injective e).comp (primeGraphCoordinates_injective hq B)
  have ran : LinearMap.range f = (recoveryGraphLattice A e metric).carrierModule := by
    rw [LinearMap.range_comp, primeGraphCoordinates_range B hB]
    rfl
  let forward := (LinearEquiv.ofInjective f inj).trans (LinearEquiv.ofEq _ _ ran)
  exact ((Pi.basis fun _ : Fin d ⊕ Fin t => basis).map (forward.restrictScalars ℤ)).reindex
    (Equiv.sigmaEquivProd _ _)

theorem recoveryGraphBasisFrom_apply {l : ℕ} (basis : Basis (Fin l) ℤ (𝓞 F))
    (A : Matrix (Fin t) (Fin d) (PrimeResidue F q)) (B : Matrix (Fin t) (Fin d) (𝓞 F))
    (hB : B.map (primeReduce F q) = A)
    (e : Fin r ≃ Fin d ⊕ Fin t) (metric : Metric F (Fin r) ℂ) (hq : q ≠ 0)
    (i : Fin d ⊕ Fin t) (j : Fin l) :
    (recoveryGraphBasisFrom basis A B hB e metric hq (i,j) : Fin r → F) =
      recoveryGraphEmbedding e (primeGraphCoordinates q B (Pi.single i (basis j))) := by
  classical
  dsimp only [recoveryGraphBasisFrom]
  rw [Basis.reindex_apply, Basis.map_apply]
  change recoveryGraphEmbedding e (primeGraphCoordinates q B ((Pi.basis fun _ => basis) ⟨i,j⟩)) = _
  simp [Pi.basis_apply]

/-- In the augmented query, the planted pair lies in the coordinate-one fiber. -/
theorem recoveryGraph_planted_mem {A : Matrix (Fin t) (Fin d) (PrimeResidue F q)}
    {u : Fin t → PrimeResidue F q}
    (x : Fin d → 𝓞 F) (y : Fin t → 𝓞 F)
    (sample : (fun i => primeReduce F q (y i)) - A *ᵥ (fun i => primeReduce F q (x i)) = u)
    (e : Fin r ≃ Fin (d+1) ⊕ Fin t) (metric : Metric F (Fin r) ℂ) :
    let z := recoveryGraphEmbedding e (primeDecoderVector x y 1)
    z ∈ (recoveryGraphLattice (primeDecoderMatrix A u) e metric).carrierModule ∧
      z (e.symm (.inl (Fin.last d))) = 1 := by
  refine ⟨Submodule.mem_map_of_mem (f := recoveryGraphEmbedding e)
    (primeDecoderVector_mem.mpr ?_), ?_⟩
  · simpa using sample
  · change (primeDecoderVector x y 1 (e (e.symm (.inl (Fin.last d)))) : F) = 1
    simp [primeDecoderVector]

end PrimeFiltration
