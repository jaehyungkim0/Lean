import PrimeFiltration.PrimeMetricComparison
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
import QL.Lattice.Euclid.Volume.Map

namespace PrimeFiltration

open NumberField QL QL.Euclid
open scoped InnerProductSpace ComplexConjugate

variable {p : ℕ} [hp : Fact p.Prime] {K : Type} [Field K] [NumberField K]
  [IsCyclotomicExtension {p} ℚ K] {ζ : K}

/-- Use all complex embeddings, with their coordinatewise real inner product.
The lattice and its dual live in the real span of the embedded lattice. -/
abbrev PrimeArchimedeanSpace (K : Type) [Field K] [NumberField K] :=
  EuclideanSpace ℂ (K →ₐ[ℚ] ℂ)

noncomputable def primeArchimedeanScale (p : ℕ) : ℝ :=
  Real.sqrt (primeMetricDistortion p / (p : ℝ))

noncomputable def primeArchimedeanEmbedding (p : ℕ) (K : Type) [Field K] [NumberField K] :
    (𝓞 K) →ₗ[ℤ] PrimeArchimedeanSpace K where
  toFun x := WithLp.toLp 2 fun σ => (primeArchimedeanScale p : ℂ) * σ (x : K)
  map_add' x y := by
    ext σ
    change (_ : ℂ) * σ (↑(x+y) : K) = _ + _
    simp [mul_add]
  map_smul' a x := by
    ext σ
    change (_ : ℂ) * σ (↑(a • x) : K) = a • (_ * σ (x : K))
    simp [zsmul_eq_mul,mul_left_comm]

/-- An integral ideal embedded with the unit-covolume trace metric. -/
noncomputable def primeIdealEuclideanLattice (p : ℕ) (I : Ideal (𝓞 K)) :
    Submodule ℤ (PrimeArchimedeanSpace K) :=
  (I.restrictScalars ℤ).map (primeArchimedeanEmbedding p K)

theorem primeArchimedean_scale_sq :
    primeArchimedeanScale p ^ 2 = primeMetricDistortion p / p := by
  unfold primeArchimedeanScale
  exact Real.sq_sqrt (div_nonneg (primeMetricDistortion_pos hp.out.two_le).le (Nat.cast_nonneg _))

omit [IsCyclotomicExtension {p} ℚ K] in
theorem primeRoot_norm_embedding (hz : IsPrimitiveRoot ζ p) (σ : K →ₐ[ℚ] ℂ) : ‖σ ζ‖ = 1 := by
  apply Complex.norm_eq_one_of_pow_eq_one _ hp.out.ne_zero
  rw [← map_pow,hz.pow_eq_one,map_one]

private theorem primeArchimedean_inner_basis (hz : IsPrimitiveRoot ζ p) (i j : Fin (p-1)) :
    ⟪primeArchimedeanEmbedding p K (shiftedIntegralBasis hz i),
      primeArchimedeanEmbedding p K (shiftedIntegralBasis hz j)⟫_ℝ =
      (primeMetricDistortion p / p) *
      (Algebra.trace ℚ K ((shiftedIntegralBasis hz j : K) * (shiftedIntegralBasis hz i : K)⁻¹) : ℝ) := by
  classical
  let u := (shiftedIntegralBasis hz i : K)
  let v := (shiftedIntegralBasis hz j : K)
  let c := primeArchimedeanScale p
  have root (σ : K →ₐ[ℚ] ℂ) : ‖σ u‖ = 1 := by
    dsimp [u]
    rw [shiftedIntegralBasis_apply hz,map_pow,norm_pow,primeRoot_norm_embedding hz σ,one_pow]
  have entry (σ : K →ₐ[ℚ] ℂ) :
      ⟪(c : ℂ) * σ u, (c : ℂ) * σ v⟫_ℝ = c^2 * (σ (v*u⁻¹)).re := by
    rw [Complex.inner,map_mul,Complex.conj_ofReal,← Complex.inv_eq_conj (root σ)]
    simp only [map_mul, map_inv₀]
    rw [show (c : ℂ) * σ v * ((c : ℂ) * (σ u)⁻¹) = ((c^2 : ℝ) : ℂ) * (σ v * (σ u)⁻¹) by push_cast; ring,
      Complex.re_ofReal_mul]
  rw [PiLp.inner_apply]
  change (∑ σ : K →ₐ[ℚ] ℂ, ⟪(c : ℂ) * σ u, (c : ℂ) * σ v⟫_ℝ) = _
  simp_rw [entry]
  rw [← Finset.mul_sum, ← Complex.re_sum, ← trace_eq_sum_embeddings ℂ,
    show c^2 = primeMetricDistortion p / p from primeArchimedean_scale_sq]
  simp [u,v]

theorem primeArchimedean_gram (hz : IsPrimitiveRoot ζ p) :
    Matrix.gram ℝ (fun i => primeArchimedeanEmbedding p K (shiftedIntegralBasis hz i)) =
      primeUnitCovolumeGram p := by
  classical
  have pen : (↑(p-1) : ℝ) ≠ 0 := by exact_mod_cast (show p-1 ≠ 0 by have := hp.out.two_le; omega)
  have p0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  ext i j
  rw [Matrix.gram_apply, real_inner_comm, primeArchimedean_inner_basis hz,
    primeUnitCovolumeGram_rescale hz]
  simp only [Matrix.smul_apply, smul_eq_mul, primeNormalizedTraceGram, Matrix.of_apply]
  field_simp

theorem primeArchimedean_independent (hz : IsPrimitiveRoot ζ p) :
    LinearIndependent ℝ (fun i => primeArchimedeanEmbedding p K (shiftedIntegralBasis hz i)) := by
  apply Matrix.linearIndependent_of_det_gram_ne_zero
  rw [primeArchimedean_gram hz, primeUnitCovolumeGram_det hp.out.two_le]
  exact one_ne_zero

theorem primeIdealEuclidean_isDiscrete (hz : IsPrimitiveRoot ζ p) (I : Ideal (𝓞 K)) :
    IsDiscreteLattice (primeIdealEuclideanLattice p I) :=
  isLat_map (shiftedIntegralBasis hz) (primeArchimedean_independent hz) _

theorem primeIdealEuclidean_rank (hz : IsPrimitiveRoot ζ p) {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) :
    latticeRank (primeIdealEuclideanLattice p I) = p-1 := by
  have idx : (I.restrictScalars ℤ).toAddSubgroup.index ≠ 0 :=
    fun z => hI (Ideal.absNorm_eq_zero_iff.1 z)
  simpa only [primeIdealEuclideanLattice,Fintype.card_fin] using rk_map (shiftedIntegralBasis hz) (primeArchimedean_independent hz) idx

theorem primeIdealEuclidean_covol (hz : IsPrimitiveRoot ζ p) {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) :
    covolume (primeIdealEuclideanLattice p I) = Ideal.absNorm I := by
  have idx : (I.restrictScalars ℤ).toAddSubgroup.index ≠ 0 :=
    fun z => hI (Ideal.absNorm_eq_zero_iff.1 z)
  have h := covol_map (shiftedIntegralBasis hz) (primeArchimedean_independent hz) idx
  rw [spannedLattice_eq_span_univ, Set.image_univ] at h
  have cv := covol_sq_span (primeArchimedean_independent hz)
  rw [primeArchimedean_gram hz, primeUnitCovolumeGram_det hp.out.two_le] at cv
  have one := (pow_eq_one_iff_of_nonneg (isLat_span (primeArchimedean_independent hz)).covol_pos.le
    two_ne_zero).1 cv
  rw [one,mul_one] at h
  exact h

end PrimeFiltration
