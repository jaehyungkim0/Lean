import PrimeFiltration.PeriodFiltrationRows
import PrimeFiltration.PeriodExactCriteria
import QL.Papers.P01.Weyl

namespace PrimeFiltration.OneField

open QL QL.P01 QL.Approx Matrix Module NumberField

/-- The public output code, from the saturated candidate groups and their
written degrees. -/
noncomputable def writtenPeriodFiltration {n δ : ℕ} {F : Type} [Field F] [NumberField F]
    {θ : Basis (Fin n) ℚ F} {U : HermitianLattice F (Fin δ)}
    (T : Fin n → Fin n → Fin n → ℚ) (x : WrittenLattice n δ)
    (W : List (WrittenSaturated θ U)) : List (List (List ℤ)) :=
  (writtenExactVertices T x.2 W).map (fun X => writtenFiltrationRows x X.1)

variable {p n δ : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ F} {A : Fin n → Finset (ZMod p)} [IsTotallyReal F]

theorem writtenPeriodFiltration_spec_of_table {n δ : ℕ} {L : Type} [Field L] [NumberField L] [IsTotallyReal L]
    {β : Basis (Fin n) ℚ L} {T : Fin n → Fin n → Fin n → ℚ}
    (hT : IsMultiplicationTable β T) (hD : writtenPeriodDiscriminant T = (NumberField.discr L : ℚ))
    (x : WrittenLattice n δ) (U : HermitianLattice L (Fin δ)) (hx : IsEncodingOf β x U)
    (W : List (WrittenSaturated β U))
    (contains : ∀ Y, U.degree.IsTerm Y → Y ∈ chainOf WrittenSaturated.read W) :
    IsFiltrationOver β x U (writtenPeriodFiltration T x W) := by
  let V := writtenExactVertices T x.2 W
  obtain ⟨order,terms⟩ := writtenExactVertices_spec_of_table hT hD x U hx W contains
  refine ⟨V.map WrittenSaturated.read, ?_, order, fun Y => (terms Y).trans isTerm_iff_library.symm⟩
  unfold writtenPeriodFiltration
  change List.Forall₂ (Generate β x) (V.map _) (V.map WrittenSaturated.read)
  induction V with
  | nil => exact .nil
  | cons Y rest ih => exact .cons (writtenFiltrationRows_generate x hx Y) ih

theorem writtenPeriodFiltration_spec (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ F θ A)
    (size : ∀ i, (A i).card = finrank F K)
    (x : WrittenLattice n δ) (U : HermitianLattice F (Fin δ)) (hx : IsEncodingOf θ x U)
    (W : List (WrittenSaturated θ U))
    (contains : ∀ Y, U.degree.IsTerm Y → Y ∈ chainOf WrittenSaturated.read W) :
    let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
    IsFiltrationOver θ x U (writtenPeriodFiltration T x W) :=
  writtenPeriodFiltration_spec_of_table (periodMultiplicationTable_eq hz pres size)
    (writtenPeriodDiscriminant_eq hz pres size) x U hx W contains

/-- Rank one needs only the two original saturated endpoints. -/
theorem writtenPeriodRankOneFiltration_spec {U : HermitianLattice F (Fin 1)} {x : WrittenLattice n 1}
    (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ F θ A)
    (size : ∀ i, (A i).card = finrank F K) (hx : IsEncodingOf θ x U) (rank : U.rank = 1) :
    let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
    IsFiltrationOver θ x U
      (writtenPeriodFiltration T x [writtenSaturatedZero θ U, writtenSaturatedWhole θ x U hx]) := by
  intro T
  apply writtenPeriodFiltration_spec hz pres size x U hx
  intro Y _
  have rk : U.degree.rk ⊤ = 1 := rank
  have e : U.degree.rk Y = 0 ∨ U.degree.rk Y = 1 := by
    have := (U.degree.rk_le_top Y).trans_eq rk
    omega
  rcases e with e|e
  · have y : Y = ⊥ := by
      by_contra h
      exact (U.degree.rk_strictMono (lt_of_le_of_ne bot_le (Ne.symm h))).ne
        (U.degree.rk_bot.trans e.symm)
    exact mem_chainOf.2 ⟨writtenSaturatedZero θ U, by simp, (writtenSaturatedZero_read θ U).trans y.symm⟩
  · have y : Y = ⊤ := by
      by_contra h
      exact (U.degree.rk_strictMono (lt_of_le_of_ne le_top h)).ne (e.trans rk.symm)
    exact mem_chainOf.2 ⟨writtenSaturatedWhole θ x U hx, by simp, (writtenSaturatedWhole_read θ x U hx).trans y.symm⟩

end PrimeFiltration.OneField
