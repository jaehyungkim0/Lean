import PrimeFiltration.PeriodShapeSubmodule
import PrimeFiltration.PeriodDiscriminant
import PrimeFiltration.PeriodImprovementWrittenAxis
import QL.Lattice.Hermitian.Euclid.Basic
import QL.NumberField.Ideal.Codifferent

namespace PrimeFiltration.OneField

open QL QL.P01 Matrix Module NumberField Submodule

/-- Gram matrix divided by the field degree, in the canonical integer
basis of a written saturated group. -/
noncomputable def writtenSaturatedGram {n δ : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (H : WrittenCovariance (n := n) (r := δ)) (Y : Submodule ℤ (Fin δ → Fin n → ℚ)) :
    Matrix (Fin (finrank ℤ Y)) (Fin (finrank ℤ Y)) ℚ :=
  let v := rankBasis (finrank ℤ Y) Y
  Matrix.of fun i j => writtenPeriodTrace T
    (periodDotProduct T (v i) (fun a => periodDotProduct T (H a) (v j))) / n

theorem WrittenSaturated.basis_exists {n δ : ℕ} {F : Type} [Field F] [NumberField F]
    {θ : Basis (Fin n) ℚ F} {U : HermitianLattice F (Fin δ)} (Y : WrittenSaturated θ U) :
    ∃ b : Basis (Fin (finrank ℤ Y.1)) ℤ Y.read.1,
      ∀ j, (b j : Fin δ → F) = periodReadTableau θ (Equiv.refl _) (rankBasis (finrank ℤ Y.1) Y.1 j) := by
  let read := periodReadTableau θ (Equiv.refl (Fin δ))
  let r := finrank ℤ Y.1
  have inj : Function.Injective read := fun x y h => funext fun i =>
    θ.equivFun.symm.injective (congrFun h i)
  have fg₀ : Y.read.1.FG := U.fg_of_le Y.read.2.le
  let _ : Module.Finite ℤ Y.read.1 := finite_int_of_fg fg₀
  have fg : Y.1.FG := (Submodule.fg_map_iff read inj).1 (Y.map_read.symm ▸ Module.Finite.iff_fg.mp (finite_int_of_fg fg₀))
  let v := rankBasis r Y.1
  have hInd : LinearIndependent ℤ (read ∘ v) :=
    (linearIndependent_rankBasis fg rfl).map' read (LinearMap.ker_eq_bot.2 inj)
  have span : spannedLattice (read ∘ v) = Y.read.1.restrictScalars ℤ := by
    change Submodule.span ℤ (Set.range (read ∘ v)) = _
    rw [Set.range_comp, ← Submodule.map_span, span_rankBasis fg le_rfl]
    exact Y.map_read
  have b : IsBasis (read ∘ v) (Y.read.1.restrictScalars ℤ) ℚ :=
    ⟨(LinearIndependent.iff_fractionRing ℤ ℚ).1 hInd, span⟩
  exact ⟨b.toBasis, b.coe_toBasis⟩

set_option maxHeartbeats 2200000 in
theorem writtenSaturatedGram_det_eq_of_table {n δ : ℕ} {L : Type} [Field L] [NumberField L] [IsTotallyReal L]
    {β : Basis (Fin n) ℚ L} {T : Fin n → Fin n → Fin n → ℚ}
    (hT : IsMultiplicationTable β T)
    (x : WrittenLattice n δ) (U : HermitianLattice L (Fin δ)) (hx : IsEncodingOf β x U)
    (Y : WrittenSaturated β U) :
    ((writtenSaturatedGram T x.2 Y.1).det : ℝ) = U.metric.covol Y.read.1 ^ 2 := by
  obtain ⟨b,hb⟩ := Y.basis_exists
  rw [U.metric.covol_sq b, Rat.cast_det]
  congr 1
  apply Matrix.ext
  intro i j
  let v := rankBasis (finrank ℤ Y.1) Y.1
  let H := x.2.map β.equivFun.symm
  let y a := periodReadTableau β (Equiv.refl _) (v a)
  have row (a : Fin δ) :
      β.equivFun.symm (periodDotProduct T (x.2 a) (v j)) = (H *ᵥ y j) a :=
    decode_periodDotProduct_of_table hT _ _
  have bilinear :
      β.equivFun.symm (periodDotProduct T (v i) (fun a => periodDotProduct T (x.2 a) (v j))) =
      y i ⬝ᵥ H *ᵥ y j := by
    rw [decode_periodDotProduct_of_table hT]
    exact congrArg (fun z => y i ⬝ᵥ z) (funext row)
  have nEq : finrank ℚ L = n := by simpa using finrank_eq_card_basis β
  change ((writtenPeriodTrace T
      (periodDotProduct T (v i) (fun a => periodDotProduct T (x.2 a) (v j)))) / n : ℚ) =
      U.metric.inner (b i) (b j)
  rw [writtenPeriodTrace_eq_of_table hT, bilinear, hx.2.2.inner_eq, tr_apply, nEq, hb, hb]

variable {p n δ : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ F} {A : Fin n → Finset (ZMod p)}

theorem writtenSaturatedGram_det_eq [IsTotallyReal F] (hz : IsPrimitiveRoot ζ p)
    (pres : IsPeriodPresentation ζ F θ A) (size : ∀ i, (A i).card = finrank F K)
    (x : WrittenLattice n δ) (U : HermitianLattice F (Fin δ)) (hx : IsEncodingOf θ x U)
    (Y : WrittenSaturated θ U) :
    let T := periodMultiplicationTable p (fun a => (A a).image ZMod.val)
    ((writtenSaturatedGram T x.2 Y.1).det : ℝ) = U.metric.covol Y.read.1 ^ 2 :=
  writtenSaturatedGram_det_eq_of_table (periodMultiplicationTable_eq hz pres size) x U hx Y

end PrimeFiltration.OneField
