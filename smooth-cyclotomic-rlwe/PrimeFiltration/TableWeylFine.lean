import PrimeFiltration.TableWeylTidySize
import PrimeFiltration.TableWeylScaleLower
import PrimeFiltration.PeriodDegreeUpperCost

namespace PrimeFiltration

open QL QL.P01 QL.Shape Matrix Module NumberField OneField

set_option maxHeartbeats 2150000 in
/-- Majorants produced by the dyadic normalization or by the square-root
step have a uniform polynomial encoding when their log bound is bounded. -/
theorem tableWeylFine_small {Γ : Ctx} {p n δ y : Γ.ι → ℕ}
    {F : Γ.ι → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)] [∀ i, IsTotallyReal (F i)]
    {θ : ∀ i, Basis (Fin (n i)) ℚ (F i)}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ} {one : ∀ i, Fin (n i) → ℚ}
    {U : ∀ i, LatData (F i) (Fin (δ i))}
    {x : ∀ i, WrittenLattice (n i) (δ i)} {ν : ∀ i, Shape (δ i)}
    (hn : PolyU Γ n) (hδ : PolyU Γ δ) (hp : Poly Γ p) (hx : Poly Γ x) (hy : PBd Γ y)
    (frame : Flags Γ ν) (hT : Poly Γ T) (ho : Poly Γ one)
    (ht : ∀ i, IsMultiplicationTable (θ i) (T i))
    (unit : ∀ i, (θ i).equivFun.symm (one i) = 1)
    (B₀ : ∀ i, Basis (Fin (n i)) ℤ (𝓞 (F i))) (hB₀ : ∀ i j, (B₀ i j : F i) = θ i j)
    (enc : ∀ i, IsEncodingOf (θ i) (x i) (U i).lat) (v₀ : ∀ i, Place (F i)) :
    let H := fun i => tableWrittenWeylMetric (T i) (one i) (x i).2 (ν i) (Enumeration.equiv (SST (ν i)))
    Small Γ (fun i => WrittenNormalizedMajorant (n i) (writtenShapeRank (ν i))) fun i c =>
      ((U i).weylN (ν i)).IsMajorized (decodeWeylMajorant (θ i) ⟨ν i,c⟩).2 ∧
      TableWeylTidy (p i) (T i) (H i) c ∧
      (decodeWeylMajorant (θ i) ⟨ν i,c⟩).2.logBound ≤ y i := by
  intro H
  let r i := writtenShapeRank (ν i)
  let e i := Enumeration.equiv (SST (ν i))
  let W i := tableWrittenWeylLattice (T i) (one i) (x i) (ν i) (e i)
  let base i := tableImprovementEntryBound (T i) (one i) ((r i : ℚ) • (W i).2)
  let lo i := tableWeylScaleLower (T i) (one i) (W i)
  let d i := writtenImprovementIntegralDenom (W i)
  have hr : PolyU Γ r := frame.enum.enumCard
  have hW : Poly Γ W := tableWrittenWeylLattice_poly hn hδ frame hT ho hx
  have hbase : Poly Γ base := tableImprovementEntryBound_poly hn hT ho (by poly)
  have hlo : Poly Γ lo := tableWeylScaleLower_poly hn hr hT ho hW
  have hd : Poly Γ d := writtenImprovementIntegralDenom_poly hn hr hW
  have lower (i : Γ.ι) : 0 < lo i := tableWeylScaleLower_pos ..
  have τ (i : Γ.ι) : 0 < periodMetricLowerWithIdentity (T i) (tableLatticeIdentity (T i)) (H i) := by
    have metric : decodeTableauForm (θ i) (e i) (H i) = ((U i).weylN (ν i)).T := by
      apply decodeTableauForm_of_matrix
      have id := tableWrittenWeylMetric_eq (ht i) (one i) (unit i) (x i).2 (ν i) (e i)
      rw [primePowerLatDataMetric_eq (x i) (U i) (enc i) (v₀ i)] at id
      simpa only [H, e, LatData.weylN_T] using id
    have pos (v : Place (F i)) : ((H i).map (θ i).equivFun.symm |>.map v).PosDef := by
      have m : (H i).map (θ i).equivFun.symm = (decodeTableauForm (θ i) (e i) (H i)).submatrix (e i) (e i) := by
        ext a b
        simp only [Matrix.map_apply, decodeTableauForm, Matrix.submatrix_apply, Equiv.symm_apply_apply]
      rw [m, metric]
      exact (((U i).weylN (ν i)).totPos v).submatrix (e i).injective
    have card : Fintype.card (Fin (n i)) = Fintype.card (Place (F i)) := by
      rw [Fintype.card_fin, card_place, finrank_eq_card_basis (θ i), Fintype.card_fin]
    exact (periodMetricLowerWithIdentity_spec (ht i) (Fintype.equivOfCardEq card) _ _
      (tableLatticeIdentity_correct (ht i)) pos).1
  let a i := 2*y i
  have ha : PBd Γ a := (PBd.const 2).mul hy
  have hb := ha.add hbase.leafCount
  refine (tableWeylTidy_small hn hr hp hT hW.snd hd hlo ha hb lower τ).mono ?_
  intro i c data
  obtain ⟨good,tidy,log⟩ := data
  have sPos : 0 < c.2.2 := good.s_pos
  have bound : c.2.2 ≤ 2 ^ a i := by
    have v : (c.2.2 : ℝ) ≤ 2 ^ a i := by
      exact good.exp_logBound.ge.trans ((Real.exp_le_exp.2 log).trans (Real.exp_natCast_le_two_pow (y i)))
    exact_mod_cast v
  have l := tableWeylScaleLower_le (ht i) (one i) (unit i) (B₀ i) (hB₀ i)
    (x i) (U i) (enc i) (v₀ i) (ν i) (e i) c good
  have entries := tableWeylMajorant_entries (ht i) (one i) (unit i) (B₀ i) (hB₀ i)
    (x i) (U i) (enc i) (v₀ i) (ν i) (e i) c c.2.2 le_rfl good
  have cap : tableImprovementEntryBound (T i) (one i) ((c.2.2*r i : ℚ) • (W i).2) = c.2.2 * base i := by
    rw [show (c.2.2*r i : ℚ) • (W i).2 = c.2.2 • ((r i : ℚ) • (W i).2) from (smul_smul _ _ _).symm,
      tableImprovementEntryBound_smul (ht i) (one i) sPos.le]
  have lim : c.2.2 * base i ≤ (2 : ℚ)^(a i + QL.leafCount (base i)) := by
    rw [pow_add]
    exact mul_le_mul bound ((le_abs_self _).trans (rat_abs_le_of_leafCount le_rfl))
      (by unfold base tableImprovementEntryBound; positivity) (by positivity)
  refine ⟨tidy, by simpa only [lo,W] using l, bound, ?_, ?_⟩
  · intro j k t
    have en := entries.1 j k t
    change (c.1 j k t).den ≤ d i ∧ |c.1 j k t| ≤ _ 
    refine ⟨by simpa only [d,W] using en.1, ?_⟩
    have en' : |c.1 j k t| ≤ tableImprovementEntryBound (T i) (one i) ((c.2.2*r i : ℚ) • (W i).2) := by
      simpa only [W] using en.2
    exact (en'.trans_eq cap).trans lim
  · intro j k t
    have en' : |c.2.1 j k t| ≤ tableImprovementEntryBound (T i) (one i) ((c.2.2*r i : ℚ) • (W i).2) := by
      simpa only [W] using entries.2 j k t
    exact (en'.trans_eq cap).trans lim

end PrimeFiltration
