import PrimeFiltration.PeriodCoordinateSubgroup
import PrimeFiltration.PeriodTermCovolume
import PrimeFiltration.PeriodExactVerticesCost
import QL.Algo.Lattice.Given.Enc

namespace PrimeFiltration.OneField

open QL QL.P01 Matrix Module NumberField Real

private theorem periodIntegerEmbedding_apply_poly {Γ : Ctx} {n δ q : Γ.ι → ℕ}
    {z : ∀ i, Fin (δ i*n i) → ℤ} (hn : PolyU Γ n) (hδ : PolyU Γ δ)
    (hq : Poly Γ q) (hz : Poly Γ z) :
    Poly Γ fun i => periodIntegerEmbedding (q i) (z i) := by
  apply Poly.lam (PolyEnum.fin hδ)
  apply Poly.lam (PolyEnum.fin hn).weaken
  let Δ := (Γ.all fun i => Fin (δ i)).all fun a => Fin (n a.1)
  have k : Poly Δ fun a => finProdFinEquiv (a.1.2.1,a.2.1) := by
    let j : ∀ a : Δ.ι, Fin (n a.1.1) := fun a => a.2.1
    let i : ∀ a : Δ.ι, Fin (δ a.1.1) := fun a => a.1.2.1
    have hj : Poly Δ j := Poly.var
    have hi : Poly Δ i := Poly.var.weaken
    exact Poly.fin_mk (h := fun a => (finProdFinEquiv (i a,j a)).isLt)
      (hj.fin_val.nat_add (hn.toPoly.weaken.weaken.nat_mul hi.fin_val))
  exact (hz.weaken.weaken.app k).rat_intCast.rat_div hq.weaken.weaken.rat_natCast

set_option maxHeartbeats 1700000 in
/-- The encoding of any retained canonical term has uniformly few bits
in the original written period input. -/
theorem writtenPeriodTerm_small {Γ : Ctx} {p n δ : Γ.ι → ℕ} [∀ i, Fact (p i).Prime]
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
    Small Γ (fun i => WrittenSaturated (θ i) (U i)) fun i Y => (U i).IsTerm Y.read := by
  let T i := periodMultiplicationTable (p i) (fun a => (A i a).image ZMod.val)
  let q i := periodCarrierDenominator (x i)
  let Q i := periodCoordinateGram (T i) (x i).2 (q i)
  let disc i := writtenPeriodDiscriminant (T i)
  have hx₀ := writtenLatticeCarrier_poly hn hδ hx
  have hD := writtenPeriodDiscriminant_poly hn hT
  have hq := periodCarrierDenominator_poly hδ hx
  have hQ := periodCoordinateGram_poly hn hδ hT hx.snd hq
  let w i := (writtenDegreePoint (T i) (x i).2 (writtenLatticeCarrier (x i))).2
  have hw : Poly Γ w := (writtenDegreePoint_poly hn hδ hT hx.snd hx₀).snd
  have hdeg : PBdR Γ fun i => (U i).deg := by
    refine ((PLog.ratCast hw.rat_inv).div_ofNat 2).div_natCast (n := n) |>.congr fun i => ?_
    have eq := (writtenDegreePoint_spec (hz i) (pres i) (size i) (x i) (U i) (enc i)
      (writtenSaturatedWhole (θ i) (x i) (U i) (enc i))).2
    have hnz : (n i : ℝ) ≠ 0 := by
      exact_mod_cast (show 0 < n i by
        rw [← Fintype.card_fin (n i), ← finrank_eq_card_basis (θ i)]
        exact finrank_pos).ne'
    rw [writtenSaturatedWhole_read] at eq
    change ((w i : ℚ) : ℝ) =
      Real.exp (-(2 * (n i : ℝ) * (U i).metric.degree (U i).carrierModule)) at eq
    change Real.log (((w i)⁻¹ : ℚ) : ℝ) / 2 / (n i : ℝ) = _
    rw [Rat.cast_inv, eq, Real.log_inv, Real.log_exp, neg_neg]
    change _ = (U i).metric.degree ((U i).carrierModule)
    field_simp
  obtain ⟨y, hy, yb⟩ := hdeg
  let g i := QL.leafCount (disc i) * δ i + 4*(n i*y i)
  have hg : PBd Γ g := (hD.leafCount.mul hδ.bd).add ((PBd.const 4).mul (hn.bd.mul hy))
  have pos i : (Q i).PosDef := periodCoordinateGram_posDef (hz i) (pres i) (size i)
    (x i) (U i) (enc i) (periodCarrierDenominator_pos _)
  have sub := Small.sublattice_ht ((hδ.un_mul hn).bd) hQ.leafCount
    (fun i => Ht.of_leafCount (Q i)) pos hg
  let M i := Submodule ℤ (Fin (δ i*n i) → ℤ)
  let embed i : M i → Submodule ℤ (Fin (δ i) → Fin (n i) → ℚ) :=
    fun R => R.map (periodIntegerEmbedding (q i))
  have mapped := sub.image (f := embed) (by
    apply Poly.int_map
    · exact Poly.fun_const (PolyEnum.fin hδ).weaken
        (Poly.fun_const (PolyEnum.fin hn).weaken (Poly.const (0 : ℚ)))
    · exact Poly.var
    · exact periodIntegerEmbedding_apply_poly hn.weaken.weaken hδ.weaken.weaken
        hq.weaken.weaken Poly.var)
  refine mapped.of_leafCount_le fun i Y term => ⟨Y.1, ?_, le_rfl⟩
  let R := periodRelativeGroup (q i) Y.1
  refine ⟨R, ?_, (periodRelativeGroup_map (writtenSaturated_le_writtenCarrier (x i) (enc i) Y)).symm⟩
  rw [← Rat.cast_le (K := ℝ), Rat.cast_pow, Rat.cast_ofNat, periodRelativeGroup_gram_det (hz i) (pres i)
    (size i) (x i) (U i) (enc i) Y]
  apply periodTerm_covol_sq_le (degree := by simpa using finrank_eq_card_basis (θ i)) _ (yb i) term
  have ed := congrArg (fun v : ℚ => (v : ℝ)) (writtenPeriodDiscriminant_eq (hz i) (pres i) (size i))
  rw [Rat.cast_intCast] at ed
  rw [← ed]
  exact cast_abs_le_of_leafCount (q := disc i) le_rfl

end PrimeFiltration.OneField
