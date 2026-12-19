import PrimeFiltration.PeriodWeylTidySize
import PrimeFiltration.PeriodDegreeUpperCost

namespace PrimeFiltration.OneField

open QL QL.P01 QL.Shape Matrix Module NumberField

set_option maxHeartbeats 2150000 in
/-- Majorants produced by the dyadic normalization or by the square-root
step have a uniform polynomial encoding when their log bound is bounded. -/
theorem writtenWeylFine_small {Γ : Ctx} {p n δ y : Γ.ι → ℕ} [∀ i, Fact (p i).Prime]
    {K : Γ.ι → Type} [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    [∀ i, IsCyclotomicExtension {p i} ℚ (K i)]
    {ζ : ∀ i, K i} {F : ∀ i, IntermediateField ℚ (K i)}
    {θ : ∀ i, Basis (Fin (n i)) ℚ (F i)} {A : ∀ i, Fin (n i) → Finset (ZMod (p i))}
    {U : ∀ i, LatData (F i) (Fin (δ i))}
    {x : ∀ i, WrittenLattice (n i) (δ i)} {ν : ∀ i, Shape (δ i)}
    (hn : PolyU Γ n) (hδ : PolyU Γ δ) (hp : PolyU Γ p) (hx : Poly Γ x) (hy : PBd Γ y)
    (frame : Flags Γ ν) (hCells : Poly Γ fun i => writeCells (A i))
    (hz : ∀ i, IsPrimitiveRoot (ζ i) (p i)) (pres : ∀ i, IsPeriodPresentation (ζ i) (F i) (θ i) (A i))
    (size : ∀ i a, (A i a).card = finrank (F i) (K i))
    (realField : ∀ i (w : F i →+* ℂ), ∃ v : F i →+* ℝ, w = Complex.ofRealHom.comp v)
    (enc : ∀ i, IsEncodingOf (θ i) (x i) (U i).lat) (v₀ : ∀ i, Place (F i))
    (δpos : ∀ i, 0 < δ i) :
    let T := fun i => periodMultiplicationTable (p i) (readPeriodCells (n i) (writeCells (A i)))
    let H := fun i => writtenWeylMetric (T i) (x i).2 (ν i) (Enumeration.equiv (SST (ν i)))
    Small Γ (fun i => WrittenNormalizedMajorant (n i) (writtenShapeRank (ν i))) fun i c =>
      ((U i).weylN (ν i)).IsMajorized (decodeWeylMajorant (θ i) ⟨ν i,c⟩).2 ∧
      WrittenWeylTidy (p i) (T i) (H i) c ∧
      (decodeWeylMajorant (θ i) ⟨ν i,c⟩).2.logBound ≤ y i := by
  intro T H
  let r i := writtenShapeRank (ν i)
  let e i := Enumeration.equiv (SST (ν i))
  let W i := writtenWeylLattice (T i) (x i) (ν i) (e i)
  let D i : Matrix (Fin (n i)) (Fin (n i)) ℚ := Matrix.of (periodSharpRows (p i) (n i) (writeCells (A i)))
  let base i := periodImprovementEntryBound (T i) (D i) ((r i : ℚ) • (W i).2)
  let lo i := writtenWeylScaleLower (T i) (D i) (W i)
  let d i := writtenImprovementIntegralDenom (W i)
  have hT : Poly Γ T := periodMultiplicationTable_poly hp.toPoly (readPeriodCells_poly hn hCells)
  have hD : Poly Γ D := periodSharpRows_poly hp.toPoly hn hCells
  have hr : PolyU Γ r := frame.enum.enumCard
  have hW : Poly Γ W := writtenWeylLattice_poly hn hδ frame hT hx
  have hbase : Poly Γ base := periodImprovementEntryBound_poly hn hT hD (by poly)
  have hlo : Poly Γ lo := writtenWeylScaleLower_poly hn hr hT hD hW
  have hd : Poly Γ d := writtenImprovementIntegralDenom_poly hn hr hW
  have eq (i : Γ.ι) : T i = periodMultiplicationTable (p i) (fun a => (A i a).image ZMod.val) := by
    simp only [T, readPeriodCells_write]
  have lower (i : Γ.ι) : 0 < lo i := writtenWeylScaleLower_pos .. 
  have τ (i : Γ.ι) : 0 < periodMetricLower (T i) (H i) := by
    have metric : decodeTableauForm (θ i) (e i) (H i) = ((U i).weylN (ν i)).T := by
      apply decodeTableauForm_of_matrix
      have id := writtenWeylMetric_eq (hz i) (pres i) (size i) (x i).2 (ν i) (e i)
      rw [writtenLatDataMetric_eq (x i) (U i) (enc i) (v₀ i)] at id
      simpa only [H, eq, e, LatData.weylN_T] using id
    have pos (v : Place (F i)) : ((H i).map (θ i).equivFun.symm |>.map v).PosDef := by
      have m : (H i).map (θ i).equivFun.symm = (decodeTableauForm (θ i) (e i) (H i)).submatrix (e i) (e i) := by
        ext a b
        simp only [Matrix.map_apply, decodeTableauForm, Matrix.submatrix_apply, Equiv.symm_apply_apply]
      rw [m, metric]
      exact (((U i).weylN (ν i)).totPos v).submatrix (e i).injective
    rw [eq]
    exact (periodMetricLower_spec (hz i) (pres i) (size i) (realField i) (H i) pos).1
  let a i := 2*y i
  have ha : PBd Γ a := (PBd.const 2).mul hy
  have hb := ha.add hbase.leafCount
  refine (writtenWeylTidy_small hn hr hp.toPoly hT hW.snd hd hlo ha hb lower τ).mono ?_
  intro i c data
  obtain ⟨good,tidy,log⟩ := data
  have sPos : 0 < c.2.2 := good.s_pos
  have bound : c.2.2 ≤ 2 ^ a i := by
    have v : (c.2.2 : ℝ) ≤ 2 ^ a i := by
      exact good.exp_logBound.ge.trans ((Real.exp_le_exp.2 log).trans (Real.exp_natCast_le_two_pow (y i)))
    exact_mod_cast v
  have l := writtenWeylScaleLower_le (hz i) (pres i) (size i) (realField i)
    (x i) (U i) (enc i) (v₀ i) (δpos i) (ν i) (e i) c good
  have entries := writtenWeylMajorant_entries (hz i) (pres i) (size i) (realField i)
    (x i) (U i) (enc i) (v₀ i) (δpos i) (ν i) (e i) c c.2.2 le_rfl good
  have cap : periodImprovementEntryBound (T i) (D i) ((c.2.2*r i : ℚ) • (W i).2) = c.2.2 * base i := by
    rw [show (c.2.2*r i : ℚ) • (W i).2 = c.2.2 • ((r i : ℚ) • (W i).2) from (smul_smul _ _ _).symm,
      eq, periodImprovementEntryBound_smul (hz i) (pres i) (size i) (D i) sPos.le]
    simp only [base, eq]
  have lim : c.2.2 * base i ≤ (2 : ℚ)^(a i + QL.leafCount (base i)) := by
    rw [pow_add]
    exact mul_le_mul bound ((le_abs_self _).trans (rat_abs_le_of_leafCount le_rfl))
      (by unfold base periodImprovementEntryBound; positivity) (by positivity)
  refine ⟨tidy, by simpa only [lo,W,D,eq] using l, bound, ?_, ?_⟩
  · intro j k t
    have en := entries.1 j k t
    change (c.1 j k t).den ≤ d i ∧ |c.1 j k t| ≤ _ 
    refine ⟨by simpa only [d,W,eq] using en.1, ?_⟩
    have en' : |c.1 j k t| ≤ periodImprovementEntryBound (T i) (D i) ((c.2.2*r i : ℚ) • (W i).2) := by
      simpa only [D,W,eq] using en.2
    exact (en'.trans_eq cap).trans lim
  · intro j k t
    have en' : |c.2.1 j k t| ≤ periodImprovementEntryBound (T i) (D i) ((c.2.2*r i : ℚ) • (W i).2) := by
      simpa only [D,W,eq] using entries.2 j k t
    exact (en'.trans_eq cap).trans lim

end PrimeFiltration.OneField
