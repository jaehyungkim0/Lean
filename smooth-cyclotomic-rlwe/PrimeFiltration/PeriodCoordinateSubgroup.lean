import PrimeFiltration.PeriodCoordinateGram
import QL.Algo.Lattice.Rat.Gram

namespace PrimeFiltration.OneField

open QL QL.P01 Matrix Module NumberField

/-- Integer coordinates of a written group in the fixed input grid. -/
noncomputable def periodRelativeGroup {n δ : ℕ} (q : ℕ)
    (Y : Submodule ℤ (Fin δ → Fin n → ℚ)) : Submodule ℤ (Fin (δ*n) → ℤ) :=
  Y.comap (periodIntegerEmbedding q)

theorem writtenSaturated_le_writtenCarrier {n δ : ℕ} {F : Type} [Field F] [NumberField F]
    {θ : Basis (Fin n) ℚ F} {U : HermitianLattice F (Fin δ)}
    (x : WrittenLattice n δ) (hx : IsEncodingOf θ x U) (Y : WrittenSaturated θ U) :
    Y.1 ≤ writtenLatticeCarrier x := by
  let read := periodReadTableau θ (Equiv.refl (Fin δ))
  have inj : Function.Injective read := fun a b h => funext fun i =>
    θ.equivFun.symm.injective (congrFun h i)
  apply (Submodule.map_le_map_iff_of_injective inj _ _).1
  rw [Y.map_read, writtenLatticeCarrier_map θ (Equiv.refl _) x U hx.2.1]
  exact Y.read.2.le

theorem periodRelativeGroup_map {n δ : ℕ} {x : WrittenLattice n δ}
    {Y : Submodule ℤ (Fin δ → Fin n → ℚ)} (hY : Y ≤ writtenLatticeCarrier x) :
    (periodRelativeGroup (periodCarrierDenominator x) Y).map (periodIntegerEmbedding (periodCarrierDenominator x)) = Y := by
  rw [periodRelativeGroup, Submodule.map_comap_eq]
  exact inf_eq_right.mpr (hY.trans (writtenLatticeCarrier_le_periodIntegerEmbedding x))

set_option maxHeartbeats 1600000 in
theorem periodRelativeGroup_gram_det_of_table {n δ : ℕ} {E : Type} [Field E] [NumberField E]
    [IsTotallyReal E] {θ : Basis (Fin n) ℚ E} {T : Fin n → Fin n → Fin n → ℚ}
    (hT : IsMultiplicationTable θ T)
    (x : WrittenLattice n δ) (U : HermitianLattice E (Fin δ)) (hx : IsEncodingOf θ x U)
    (Y : WrittenSaturated θ U) :
    let q := periodCarrierDenominator x
    let R := periodRelativeGroup q Y.1
    ((gramOf (periodCoordinateGram T x.2 q) R).det : ℝ) = U.metric.covol Y.read.1 ^ 2 := by
  classical
  intro q R
  let emb := (periodReadTableau θ (Equiv.refl (Fin δ))).comp (periodIntegerEmbedding q)
  have readInj : Function.Injective (periodReadTableau θ (Equiv.refl (Fin δ))) :=
    fun a b h => funext fun i => θ.equivFun.symm.injective (congrFun h i)
  have inj : Function.Injective emb :=
    readInj.comp (periodIntegerEmbedding_injective (periodCarrierDenominator_pos x))
  let b := hnfOf R
  have span : Submodule.span ℤ (Set.range (fun j => b j)) = R := rowSpan_basisOf R
  have indep : LinearIndependent ℤ (fun j => b j) := (hnfBasis_spec (P := R) rfl).1.linearIndependent
  have isBasis : IsBasis (emb ∘ fun j => b j) (Y.read.1.restrictScalars ℤ) ℚ := by
    refine ⟨(LinearIndependent.iff_fractionRing ℤ ℚ).1 (indep.map' emb (LinearMap.ker_eq_bot.2 inj)), ?_⟩
    change Submodule.span ℤ (Set.range (emb ∘ fun j => b j)) = _
    rw [Set.range_comp, ← Submodule.map_span, span]
    change R.map ((periodReadTableau θ (Equiv.refl (Fin δ))).comp (periodIntegerEmbedding q)) = _
    rw [Submodule.map_comp, periodRelativeGroup_map (writtenSaturated_le_writtenCarrier x hx Y), Y.map_read]
  rw [Rat.cast_det, U.metric.covol_sq isBasis.toBasis]
  congr 1
  apply Matrix.ext
  intro i j
  change ((gramOf (periodCoordinateGram T x.2 q) R i j : ℚ) : ℝ) =
    U.metric.inner (isBasis.toBasis i) (isBasis.toBasis j)
  have bi := isBasis.coe_toBasis i
  have bj := isBasis.coe_toBasis j
  rw [bi, bj, hx.2.2.inner_eq]
  rw [periodCoordinateGram, PrimeFiltration.periodLatticeTrGram_eq_of_table hT]
  simp only [Function.comp_apply, emb, LinearMap.comp_apply, periodIntegerEmbedding_decode]
  rw [← dotProduct_trGram]
  rfl


variable {p n δ : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {E : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ E} {A : Fin n → Finset (ZMod p)} [IsTotallyReal E]

set_option maxHeartbeats 1600000 in
theorem periodRelativeGroup_gram_det (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ E θ A)
    (size : ∀ i, (A i).card = finrank E K)
    (x : WrittenLattice n δ) (U : HermitianLattice E (Fin δ)) (hx : IsEncodingOf θ x U)
    (Y : WrittenSaturated θ U) :
    let T := periodMultiplicationTable p (fun a => (A a).image ZMod.val)
    let q := periodCarrierDenominator x
    let R := periodRelativeGroup q Y.1
    ((gramOf (periodCoordinateGram T x.2 q) R).det : ℝ) = U.metric.covol Y.read.1 ^ 2 :=
  periodRelativeGroup_gram_det_of_table (periodMultiplicationTable_eq hz pres size) x U hx Y

end PrimeFiltration.OneField
