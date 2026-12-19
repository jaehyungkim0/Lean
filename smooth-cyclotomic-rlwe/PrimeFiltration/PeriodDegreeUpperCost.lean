import PrimeFiltration.PeriodDegreeUpperBound
import QL.P01.Counts.Elementary.Numbers

namespace PrimeFiltration.OneField

open QL QL.P01 Matrix Module NumberField Real

/-- A single polynomial magnitude bound for all degree heights of
saturated subgroups of the presented lattice. -/
theorem writtenPeriodDegree_upper {Γ : Ctx} {p n δ : Γ.ι → ℕ} [∀ i, Fact (p i).Prime]
    {K : Γ.ι → Type} [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    [∀ i, IsCyclotomicExtension {p i} ℚ (K i)]
    {ζ : ∀ i, K i} {F : ∀ i, IntermediateField ℚ (K i)} [∀ i, IsTotallyReal (F i)]
    {θ : ∀ i, Basis (Fin (n i)) ℚ (F i)} {A : ∀ i, Fin (n i) → Finset (ZMod (p i))}
    {U : ∀ i, HermitianLattice (F i) (Fin (δ i))}
    {x : ∀ i, WrittenLattice (n i) (δ i)}
    (hn : PolyU Γ n) (hδ : PolyU Γ δ) (hx : Poly Γ x)
    (hT : Poly Γ fun i => periodMultiplicationTable (p i) (fun a => (A i a).image ZMod.val))
    (hz : ∀ i, IsPrimitiveRoot (ζ i) (p i)) (pres : ∀ i, IsPeriodPresentation (ζ i) (F i) (θ i) (A i))
    (size : ∀ i a, (A i a).card = finrank (F i) (K i)) (enc : ∀ i, IsEncodingOf (θ i) (x i) (U i)) :
    ∃ B, PBd Γ B ∧ ∀ i (Y : (U i).Saturated), (U i).metric.degree Y.1 ≤ (B i : ℝ) := by
  let T i := periodMultiplicationTable (p i) (fun a => (A i a).image ZMod.val)
  let Q i := periodCoordinateGram (T i) (x i).2 (periodCarrierDenominator (x i))
  let m i := QL.leafCount (writtenPeriodDiscriminant (T i))
  have hQ := periodCoordinateGram_poly hn hδ hT hx.snd (periodCarrierDenominator_poly hδ hx)
  have hm : PBd Γ m := (writtenPeriodDiscriminant_poly hn hT).leafCount
  have pos i : (Q i).PosDef := periodCoordinateGram_posDef (hz i) (pres i) (size i)
    (x i) (U i) (enc i) (periodCarrierDenominator_pos _)
  obtain ⟨a, ha, eigen⟩ := exists_eigen_ge hQ pos
  refine ⟨fun i => δ i * (m i + a i), hδ.bd.mul (hm.add ha), ?_⟩
  intro i Y
  have degree : finrank ℚ (F i) = n i := by simpa using finrank_eq_card_basis (θ i)
  have disc := congrArg (fun v : ℚ => (v : ℝ)) (writtenPeriodDiscriminant_eq (hz i) (pres i) (size i))
  rw [Rat.cast_intCast] at disc
  have discLe : |(NumberField.discr (F i) : ℝ)| ≤ 2 ^ m i := by
    rw [← disc]
    exact cast_abs_le_of_leafCount le_rfl
  have lower := periodRelativeGroup_covol_lower (hz i) (pres i) (size i) (x i) (U i) (enc i)
    (writtenSaturatedCoords (θ := θ i) Y) (a i) (eigen i)
  rw [writtenSaturatedCoords_read] at lower
  simpa only [Nat.cast_mul, Nat.cast_add] using periodDegree_le_of_covol_lower (U i) Y degree discLe lower

end PrimeFiltration.OneField
