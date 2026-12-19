import PrimeFiltration.PrimeIdealEuclidean
import QL.Lattice.ReverseMinkowski.RS24
import QL.Lattice.Filtration.Canonical
import QL.Lattice.Filtration.Extremes

namespace PrimeFiltration

open NumberField QL QL.Euclid
open scoped ENNReal InnerProductSpace

variable {p : ℕ} [hp : Fact p.Prime] {K : Type} [Field K] [NumberField K]
  [IsCyclotomicExtension {p} ℚ K] {ζ : K}

/-- Coordinatewise multiplication on the complex embedding space, viewed
as a real-linear map. -/
noncomputable def primeArchimedeanMultiply (a : K) : PrimeArchimedeanSpace K →ₗ[ℝ] PrimeArchimedeanSpace K where
  toFun x := WithLp.toLp 2 fun σ => σ a * x σ
  map_add' x y := by ext σ; exact mul_add _ _ _
  map_smul' r x := by
    ext σ
    change (_ : ℂ) * ((r : ℂ) * x σ) = (r : ℂ) * (_ * x σ)
    ring

omit hp [IsCyclotomicExtension {p} ℚ K] in
theorem primeArchimedeanMultiply_embedding (a x : 𝓞 K) :
    primeArchimedeanMultiply (a : K) (primeArchimedeanEmbedding p K x) =
      primeArchimedeanEmbedding p K (a*x) := by
  ext σ
  change σ (a : K) * ((primeArchimedeanScale p : ℂ) * σ (x : K)) =
    (primeArchimedeanScale p : ℂ) * σ ((a : K) * (x : K))
  rw [map_mul]
  ring

theorem primeArchimedeanMultiply_injective {a : K} (h : a ≠ 0) :
    Function.Injective (primeArchimedeanMultiply a) := by
  intro x y eq
  ext σ
  have c := congrArg (fun z : PrimeArchimedeanSpace K => z σ) eq
  exact mul_left_cancel₀ (by simpa using h : σ a ≠ 0) c

omit [IsCyclotomicExtension {p} ℚ K] in
theorem primeArchimedeanMultiply_norm (hz : IsPrimitiveRoot ζ p) (y : PrimeArchimedeanSpace K) :
    ‖primeArchimedeanMultiply ζ y‖ = ‖y‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  apply Finset.sum_congr rfl
  intro σ _
  change ‖σ ζ * y σ‖ ^ 2 = ‖y σ‖ ^ 2
  rw [norm_mul,primeRoot_norm_embedding hz σ,one_mul]

omit [IsCyclotomicExtension {p} ℚ K] in
private theorem primeIdealEuclidean_invariant (hz : IsPrimitiveRoot ζ p) (I : Ideal (𝓞 K)) :
    linearImage (primeArchimedeanMultiply ζ) (primeIdealEuclideanLattice p I) =
      primeIdealEuclideanLattice p I := by
  let z := hz.toInteger
  let unit := (hz.toInteger_isPrimitiveRoot.isUnit hp.out.ne_zero).unit
  have unit_eq : (unit : 𝓞 K) = z := (hz.toInteger_isPrimitiveRoot.isUnit hp.out.ne_zero).unit_spec
  ext y
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨z*x,I.mul_mem_left _ hx,(primeArchimedeanMultiply_embedding z x).symm⟩
  · rintro ⟨x,hx,rfl⟩
    refine ⟨_,⟨(↑unit⁻¹ : 𝓞 K)*x,I.mul_mem_left _ hx,rfl⟩,?_⟩
    change primeArchimedeanMultiply ζ (primeArchimedeanEmbedding p K ((↑unit⁻¹ : 𝓞 K)*x)) = _
    rw [← show (z : K) = ζ from hz.coe_toInteger, primeArchimedeanMultiply_embedding,
      ← mul_assoc, ← unit_eq, Units.mul_inv, one_mul]

/-- The canonical destabilizing term is invariant under multiplication by
the primitive root. Starting from any nonzero vector in that term, the
shifted powers applied to the vector give a full-rank family in the term. -/
theorem primeIdealEuclidean_semistable (hz : IsPrimitiveRoot ζ p) {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) :
    Semistable (primeIdealEuclideanLattice p I) := by
  let L := primeIdealEuclideanLattice p I
  let h := primeIdealEuclidean_isDiscrete hz I
  have rank := primeIdealEuclidean_rank hz hI
  have npos : 0 < p-1 := by have := hp.out.two_le; omega
  have nz : L ≠ ⊥ := h.rk_eq_zero_iff.not.1 (rank.trans_ne npos.ne')
  let W := term h 1
  have first := isDestabilizing_term_one h nz
  have incl : W ≤ L := first.1.1
  have invariant : linearImage (primeArchimedeanMultiply ζ) W = W :=
    linearImage_term_eq h _ (primeIdealEuclidean_invariant hz I) (fun y _ => primeArchimedeanMultiply_norm hz y) 1
  obtain ⟨y,hy,y0⟩ := (Submodule.ne_bot_iff W).1 first.1.2.1
  obtain ⟨x,_,rfl⟩ := incl hy
  have x0 : (x : K) ≠ 0 := by
    rintro hx
    have eq : x = 0 := Subtype.ext hx
    exact y0 (by simp [eq])
  have all (m : ℕ) :
      primeArchimedeanEmbedding p K (hz.toInteger^m*x) ∈ W := by
    induction m with
    | zero => simpa using hy
    | succ m ih =>
      rw [pow_succ',mul_assoc,← primeArchimedeanMultiply_embedding]
      exact invariant ▸ ⟨_,ih,rfl⟩
  let v (i : Fin (p-1)) := primeArchimedeanEmbedding p K (shiftedIntegralBasis hz i * x)
  have mem (i : Fin (p-1)) : v i ∈ W := by
    have eq : shiftedIntegralBasis hz i = hz.toInteger^(i.val+1) := Subtype.ext (by
      change ((shiftedIntegralBasis hz i : 𝓞 K) : K) =
        (algebraMap (𝓞 K) K) (hz.toInteger^(i.val+1))
      have root_eq : (algebraMap (𝓞 K) K) hz.toInteger = ζ := hz.coe_toInteger
      rw [map_pow,root_eq]
      exact shiftedIntegralBasis_apply hz i)
    dsimp only [v]
    rw [eq]
    exact all _
  have ind : LinearIndependent ℝ v := by
    have H := (primeArchimedean_independent hz).map'
      (primeArchimedeanMultiply (x : K))
      (LinearMap.ker_eq_bot.2 (primeArchimedeanMultiply_injective x0))
    convert H using 1
    funext j
    rw [Function.comp_apply,primeArchimedeanMultiply_embedding,mul_comm]
  have span : Submodule.span ℝ (Set.range v) ≤ linearSpan W :=
    Submodule.span_le.2 (Set.range_subset_iff.2 fun i => Submodule.subset_span (mem i))
  let : IsDiscreteLattice W := h.mono incl
  have large : p-1 ≤ latticeRank W := by
    rw [IsDiscreteLattice.rk_eq_finrank_linearSpan]
    simpa only [finrank_span_eq_card ind,Fintype.card_fin] using Submodule.finrank_mono span
  have le : latticeRank L ≤ latticeRank W := rank.trans_le large
  have full : W = L :=
    congrArg Subtype.val ((degree h).eq_of_le_of_rk_eq (a := (degree h).term 1) (b := ⊤) le_top
      (le_antisymm (h.rk_mono incl) le))
  have first' : IsDestabilizing W L := first
  rw [full] at first'
  exact isDestabilizing_self_iff.1 first'

private theorem primeSemistable_dual {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {L : Submodule ℤ E} (h : IsDiscreteLattice L) (hs : Semistable L) :
    Semistable (dual L) := by
  have a := congrArg (fun x : ℝ≥0∞ => x⁻¹) h.ndMax_eq_inv
  change (ENNReal.ofReal (determinantSmoothing L))⁻¹ =
    ((extendedMinNormalizedDet (dual L))⁻¹)⁻¹ at a
  rw [inv_inv, hs.ndMax_eq h, ← ENNReal.ofReal_inv_of_pos h.nd_pos] at a
  exact semistable_iff_ndMin.2 ⟨h.dual_ne_bot hs.1,(by simpa [h.nd_dual,one_div] using a.symm)⟩

theorem primeIdealEuclidean_dual_semistable (hz : IsPrimitiveRoot ζ p) {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) :
    Semistable (dual (primeIdealEuclideanLattice p I)) :=
  primeSemistable_dual (primeIdealEuclidean_isDiscrete hz I) (primeIdealEuclidean_semistable hz hI)

/-- The Gaussian mass bounds for an ideal and its Euclidean dual at their
respective determinant-normalized widths. -/
theorem primeIdealEuclidean_gaussian_mass (hz : IsPrimitiveRoot ζ p) {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) :
    let L := primeIdealEuclideanLattice p I
    let a := (Ideal.absNorm I : ℝ) ^ ((↑(p-1) : ℝ)⁻¹)
    let t₀ := 10 * (Real.log (↑(p-1) : ℝ) + 2)
    gaussianMass (a/t₀) (L : Set (PrimeArchimedeanSpace K)) ≤ 3/2 ∧
    gaussianMass (1/(a*t₀)) (dual L : Set (PrimeArchimedeanSpace K)) ≤ 3/2 := by
  let L := primeIdealEuclideanLattice p I
  let a := (Ideal.absNorm I : ℝ) ^ ((↑(p-1) : ℝ)⁻¹)
  let t₀ := 10 * (Real.log (↑(p-1) : ℝ) + 2)
  change gaussianMass (a/t₀) (L : Set (PrimeArchimedeanSpace K)) ≤ 3/2 ∧
    gaussianMass (1/(a*t₀)) (dual L : Set (PrimeArchimedeanSpace K)) ≤ 3/2
  have h := primeIdealEuclidean_isDiscrete hz I
  have rank := primeIdealEuclidean_rank hz hI
  have cv := primeIdealEuclidean_covol hz hI
  have aEq : normalizedDet (primeIdealEuclideanLattice p I) = a := by rw [normalizedDet,rank,cv]
  have stable := primeIdealEuclidean_semistable hz hI
  have stableDual := primeIdealEuclidean_dual_semistable hz hI
  constructor
  · simpa only [rank,aEq] using
      RS24.reverse_minkowski h stable.1 h.nd_pos stable.ndMin_eq.ge
  · have dualMass := RS24.reverse_minkowski h.isLat_dual stableDual.1
      h.isLat_dual.nd_pos stableDual.ndMin_eq.ge
    simpa only [h.rk_dual,rank,h.nd_dual,aEq,div_div] using dualMass

end PrimeFiltration
