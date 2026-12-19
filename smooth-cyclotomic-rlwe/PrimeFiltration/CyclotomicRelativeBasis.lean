import PrimeFiltration.PeriodRelativeLine
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic

namespace PrimeFiltration

open Module NumberField

/-- The relative traces of cyclotomic powers span every intermediate field.
A basis selected from them has integral entries and all conjugates bounded
by the degree of the extension used for the trace. -/
theorem cyclotomic_exists_boundedIntegralBasis {m : ℕ} [NeZero m]
    {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {m} ℚ K]
    {ζ : K} (root : IsPrimitiveRoot ζ m) (L : IntermediateField ℚ K)
    {F : Type*} [Field F] [Algebra ℚ F] [Algebra F L] [IsScalarTower ℚ F L] :
    ∃ b : Basis (Fin (finrank F L)) F L,
      (∀ j, IsIntegral ℤ (b j)) ∧
      (∀ j (w : InfinitePlace L), w (b j) ≤ finrank L K) := by
  classical
  let : FiniteDimensional F L := FiniteDimensional.right ℚ F L
  let T : K →ₗ[ℚ] L := (Algebra.trace L K).restrictScalars ℚ
  let P := (root.powerBasis ℚ).basis
  have power (i : Fin (root.powerBasis ℚ).dim) : P i = ζ ^ i.val := by
    change (root.powerBasis ℚ).basis i = _
    rw [(root.powerBasis ℚ).basis_eq_pow, root.powerBasis_gen ℚ]
  let s := Set.range (fun i => T (P i))
  have spanQ : Submodule.span ℚ s = ⊤ := by
    rw [show s = T '' Set.range P by exact Set.range_comp T P,
      ← T.map_span, P.span_eq, Submodule.map_top, LinearMap.range_eq_top]
    exact Algebra.trace_surjective L K
  have spanF : ⊤ ≤ Submodule.span F s := by
    have h := Submodule.span_le_restrictScalars ℚ F s
    rw [spanQ] at h
    exact fun x _ => h (Submodule.mem_top (R := ℚ) (x := x))
  let B := Basis.ofSpan spanF
  let e := Fintype.equivFinOfCardEq (finrank_eq_card_basis B).symm
  refine ⟨B.reindex e, ?_, ?_⟩
  · intro j
    obtain ⟨i, eq⟩ := Basis.ofSpan_subset spanF (Set.mem_range_self (e.symm j))
    rw [Basis.reindex_apply, ← eq]
    apply Algebra.isIntegral_trace (R := ℤ)
    rw [power]
    exact (root.isIntegral (NeZero.pos m)).pow i.val
  · intro j w
    obtain ⟨i, eq⟩ := Basis.ofSpan_subset spanF (Set.mem_range_self (e.symm j))
    rw [Basis.reindex_apply, ← eq]
    let : Algebra L ℂ := w.embedding.toAlgebra
    change w (Algebra.trace L K (P i)) ≤ _
    rw [← InfinitePlace.norm_embedding_eq]
    change ‖algebraMap L ℂ (Algebra.trace L K (P i))‖ ≤ _
    rw [trace_eq_sum_embeddings ℂ]
    refine (norm_sum_le _ _).trans ?_
    have h (σ : K →ₐ[L] ℂ) : ‖σ (P i)‖ ≤ 1 := by
      have hn : ‖σ ζ‖ ^ m = 1 := by rw [← norm_pow, ← map_pow, root.pow_eq_one, map_one, norm_one]
      have hnorm : ‖σ ζ‖ = 1 :=
        (pow_left_inj₀ (norm_nonneg _) (by positivity) (NeZero.ne m)).mp
          (hn.trans (one_pow m).symm)
      simp [power, map_pow, norm_pow, hnorm]
    calc
      ∑ σ : K →ₐ[L] ℂ, ‖σ (P i)‖ ≤ ∑ _σ : K →ₐ[L] ℂ, (1 : ℝ) :=
        Finset.sum_le_sum fun σ _ => h σ
      _ = finrank L K := by rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, AlgHom.card]

open QL OneField in
/-- The high-slope branch of line lifting applies over every totally real
cyclotomic subfield with an explicit basis loss. -/
theorem cyclotomicRelativeLine_of_first {m : ℕ} [NeZero m]
    {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {m} ℚ K]
    {ζ : K} (root : IsPrimitiveRoot ζ m) (L : IntermediateField ℚ K) [IsTotallyReal L]
    {F I J : Type} [Field F] [NumberField F] [IsTotallyReal F] [Algebra F L]
    [IsScalarTower ℚ F L] [Fintype I] [Fintype J]
    (β : Basis J F (I → L)) (M : HermitianLattice L I)
    (rank : M.rank = 2) (deg : M.deg = 0) (G : Matrix I I L) (hG : M.metric.Over G)
    (Y : (periodRelativeRestriction β M G hG).Saturated)
    (chain : Finset (periodRelativeRestriction β M G hG).Saturated)
    {ε cutoff : ℝ} (cutoff0 : 0 ≤ cutoff)
    (bot : ⊥ ∈ chain) (top : ⊤ ∈ chain)
    (terms : ∀ W ∈ chain, (periodRelativeRestriction β M G hG).degree.IsTerm W)
    (mem : Y ∈ chain) (Yne : Y ≠ ⊥) (first : ∀ W ∈ chain, ⊥ < W → Y ≤ W)
    (poly : let D := (periodRelativeRestriction β M G hG).degree
      ∀ g ≤ D.rk ⊤, D.polygon g ≤ D.polygonOf chain g + ε)
    (high : cutoff + periodRelativeCovolShift F L + Real.log (finrank L K) + ε <
      (periodRelativeRestriction β M G hG).degree.slope ⊥ Y) :
    let Z := M.saturatedCut (periodRelativeSpan β Y.1)
    moduleRank Z.1 = 1 ∧ cutoff < M.metric.degree Z.1 := by
  obtain ⟨b, integral, bound⟩ := cyclotomic_exists_boundedIntegralBasis (F := F) root L
  have positive : (0 : ℝ) < finrank L K := by exact_mod_cast (finrank_pos : 0 < finrank L K)
  refine periodRelativeLine_of_first β b M rank deg G hG Y chain positive integral ?_
    cutoff0 bot top terms mem Yne first poly high
  intro j w
  have h := bound j (InfinitePlace.mk (Complex.ofRealHom.comp w))
  change ‖(w (b j) : ℂ)‖ ≤ _ at h
  simpa only [Complex.norm_real, Real.norm_eq_abs] using h

end PrimeFiltration
