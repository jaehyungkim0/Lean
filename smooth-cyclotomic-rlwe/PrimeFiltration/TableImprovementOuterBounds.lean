import PrimeFiltration.TableImprovementOuterIntegral
import PrimeFiltration.PeriodImprovementOuterLatticeSize
import PrimeFiltration.TableRoundingGrid
import PrimeFiltration.TableWrittenWeyl
import PrimeFiltration.PrimePowerSketchAccept

namespace PrimeFiltration

open QL QL.P01 QL.Shape QL.Square QL.Descent Matrix Module NumberField Submodule OneField
open scoped MatrixOrder

/-- Uniform rational height bound for a written form dominated by the fixed comparison form. -/
noncomputable def tableImprovementEntryBound {n r : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (one : Fin n → ℚ) (cap : WrittenCovariance (n := n) (r := r)) : ℚ :=
  (∑ a, |one a|) * (∑ t, ∑ b, |primePowerSharpRows T t b / n|) * (2*|(periodTraceGram T cap).trace|)

theorem tableImprovementEntryBound_poly {Γ : Ctx} {n r : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {one : ∀ i, Fin (n i) → ℚ}
    {cap : ∀ i, WrittenCovariance (n := n i) (r := r i)}
    (hn : PolyU Γ n) (hT : Poly Γ T) (ho : Poly Γ one) (hc : Poly Γ cap) :
    Poly Γ fun i => tableImprovementEntryBound (T i) (one i) (cap i) := by
  let en := PolyEnum.fin hn
  have unit : Poly Γ fun i => ∑ a, |one i a| := by
    apply Poly.finset_sum (QL.Poly.const (1 : ℚ)) (Poly.finset_univ en)
    exact (ho.weaken.app Poly.var).rat_abs
  have dual : Poly Γ fun i => ∑ t, ∑ b, |primePowerSharpRows (T i) t b / n i| := by
    apply Poly.finset_sum (QL.Poly.const (1 : ℚ)) (Poly.finset_univ en)
    apply Poly.finset_sum (QL.Poly.const (1 : ℚ)) (Poly.finset_univ en.weaken)
    exact ((((primePowerSharpRows_poly hn hT).weaken.weaken.app Poly.var.weaken).app Poly.var).rat_div
      hn.toPoly.weaken.weaken.rat_natCast).rat_abs
  have trace := (Poly.trace (QL.Poly.const (1 : ℚ)) (periodTraceGram_poly hT hc)).rat_abs
  exact (unit.rat_mul dual).rat_mul ((QL.Poly.const 2).rat_mul trace)

variable {n r δ g j : ℕ} {E : Type} [Field E] [NumberField E] [IsTotallyReal E]
    {θ : Basis (Fin n) ℚ E} {T : Fin n → Fin n → Fin n → ℚ}

omit [IsTotallyReal E] in
theorem tableImprovementEntryBound_le (hT : IsMultiplicationTable θ T)
    (one : Fin n → ℚ) (hOne : θ.equivFun.symm one = 1)
    (B cap : WrittenCovariance (n := n) (r := r)) (i j : Fin r) (k : Fin n)
    (pass : periodAbsLe T B cap) : |B i j k| ≤ tableImprovementEntryBound T one cap := by
  have row := Finset.single_le_sum (s := Finset.univ)
    (f := fun t : Fin n => ∑ b : Fin n, |primePowerSharpRows T t b / n|)
    (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ k)
  refine (tableRoundingCoordinate_bound hT one hOne B cap pass i j k).trans ?_
  unfold tableImprovementEntryBound
  calc
    _ ≤ (∑ a, |one a|) * (∑ b, |primePowerSharpRows T k b / n|) *
        (2 * |(periodTraceGram T cap).trace|) := by
      gcongr
      exact le_abs_self _
    _ ≤ _ := by gcongr

set_option maxHeartbeats 2000000 in
theorem tableWeylMajorant_entries (hT : IsMultiplicationTable θ T)
    (one : Fin n → ℚ) (hOne : θ.equivFun.symm one = 1)
    (B₀ : Basis (Fin n) ℤ (𝓞 E)) (hB₀ : ∀ j, (B₀ j : E) = θ j)
    (x : WrittenLattice n δ) (U : LatData E (Fin δ)) (hx : IsEncodingOf θ x U.lat)
    (v₀ : Place E) (ν : Shape δ) (e : Fin r ≃ SST ν)
    (c : WrittenNormalizedMajorant n r) (upper : ℚ) (le : c.2.2 ≤ upper)
    (good : (U.weylN ν).IsMajorized
      ⟨decodeTableauForm θ e c.1, decodeTableauForm θ e c.2.1, c.2.2⟩) :
    let W := tableWrittenWeylLattice T one x ν e
    let cap := (upper * r : ℚ) • W.2
    let bound := tableImprovementEntryBound T one cap
    (∀ i l k, (c.1 i l k).den ≤ writtenImprovementIntegralDenom W ∧ |c.1 i l k| ≤ bound) ∧
      (∀ i l k, |c.2.1 i l k| ≤ bound) := by
  classical
  intro W cap bound
  let L := (U.weylN ν)
  let F (B : WrittenCovariance (n := n) (r := r)) := decodeTableauForm θ e B
  let D (a : Fin r) := (W.1 a).2.det.natAbs
  have coord (a : Fin r) : span ℤ (Set.range (idealVector θ W a)) =
        ((U.weyl ν).ideal (e a) : Submodule (𝓞 E) E).restrictScalars ℤ :=
    writtenWeightIdeal_eq_of_table hT (primePowerIntegerBasis_span B₀ hB₀) x U hx (e a).1.wt
  have dpos (a : Fin r) : 0 < D a :=
    Int.natAbs_pos.2 (tableWrittenIdeal_det_ne_zero W a _ ((U.weyl ν).ne (e a)) (coord a))
  have axes (a : Fin r) : Pi.single (e a) (D a : E) ∈ L.carrierModule := by
    let z : Fin r → E := Pi.single a (D a : E)
    have az : z ∘ e.symm = Pi.single (e a) (D a : E) := by
      ext k
      obtain ⟨i,rfl⟩ := e.surjective k
      by_cases ha : i = a
      · subst i; simp [z]
      · simp [z, ha]
    rw [← az]
    have hw := (tableWrittenWeylLattice_spec hT one hOne B₀ hB₀ x U hx v₀ ν e).1 z
    rw [HermitianLattice.mem_reindex] at hw
    apply hw.mpr
    intro i
    obtain rfl | ne := eq_or_ne i a
    · simpa only [z, Pi.single_eq_same] using tableWrittenIdeal_natAbs_det_mem B₀ hB₀ one hOne W i
        (show 0 < (W.1 i).1 from Matrix.den_pos _)
    · rw [show z i = 0 from Pi.single_eq_of_ne ne _]
      exact Submodule.zero_mem _
  have mt : F W.2 = L.T := by
    apply decodeTableauForm_of_matrix
    have eq := tableWrittenWeylMetric_eq hT one hOne x.2 ν e
    rw [primePowerLatDataMetric_eq x U hx v₀] at eq
    exact eq
  have capEq : F cap = (((upper * Fintype.card (SST ν) : ℚ) : E) • L.T) := by
    rw [← mt, Fintype.card_congr e.symm, Fintype.card_fin]
    apply Matrix.ext
    intro a b
    change θ.equivFun.symm (((upper * r : ℚ) • W.2) (e.symm a) (e.symm b)) =
      ((upper * r : ℚ) : E) * θ.equivFun.symm (W.2 (e.symm a) (e.symm b))
    rw [Matrix.smul_apply, map_smul, Algebra.smul_def]
    rfl
  have readEq (B : WrittenCovariance (n := n) (r := r)) :
      B.map θ.equivFun.symm = (F B).submatrix e e := by
    ext a b
    simp only [F, decodeTableauForm, Matrix.map_apply, Matrix.submatrix_apply, e.symm_apply_apply]
  have mb := periodImprovementMajorized_absLe good (U.orbits_weylN ν) le
  have mag (B : WrittenCovariance (n := n) (r := r)) (h : AbsLe (F B) (F cap))
      (i l : Fin r) (k : Fin n) : |B i l k| ≤ bound := by
    apply tableImprovementEntryBound_le hT one hOne B cap i l k
    apply (primePowerAbsLe_of_table hT B cap).2
    rw [readEq, readEq, periodAbsLe_submatrix_iff]
    exact h
  have allDen (i l : Fin r) (k : Fin n) : (c.1 i l k).den ≤ writtenImprovementIntegralDenom W := by
    refine (tableWrittenIntegralForm_den_le B₀ hB₀ e L.toHermitianLattice c.1 good.integral D dpos axes i l k).trans ?_
    have each (a : Fin r) : D a ≤ ∑ b, D b :=
      Finset.single_le_sum (fun b _ => Nat.zero_le (D b)) (Finset.mem_univ a)
    unfold writtenImprovementIntegralDenom
    rw [pow_two]
    exact Nat.mul_le_mul (each i) (each l)
  exact ⟨fun i l k => ⟨allDen i l k, mag c.1 (capEq ▸ mb.1) i l k⟩,
    mag c.2.1 (capEq ▸ mb.2)⟩


set_option maxHeartbeats 2000000 in
theorem tableImprovementOuterLattice_bounds (hT : IsMultiplicationTable θ T)
    (one : Fin n → ℚ) (hOne : θ.equivFun.symm one = 1)
    (B₀ : Basis (Fin n) ℤ (𝓞 E)) (hB₀ : ∀ j, (B₀ j : E) = θ j)
    (x : WrittenLattice n δ) (U : LatData E (Fin δ)) (hx : IsEncodingOf θ x U.lat)
    (v₀ : Place E) (hg : g ∈ Set.Ioo 0 δ) (e : Fin r ≃ SST ((2*j) • ω δ g))
    (c : WrittenNormalizedMajorant n r) (upper : ℚ) (le : c.2.2 ≤ upper)
    (good : (calculus U hg j).L.IsMajorized
      ⟨decodeTableauForm θ e c.1, decodeTableauForm θ e c.2.1, c.2.2⟩) :
    let W := tableWrittenWeylLattice T one x ((2*j) • ω δ g) e
    let cap := (upper * r : ℚ) • W.2
    let bound := tableImprovementEntryBound T one cap
    (∀ i l k, (c.1 i l k).den ≤ writtenImprovementIntegralDenom W ∧ |c.1 i l k| ≤ bound) ∧
      (∀ i l k, |c.2.1 i l k| ≤ bound) :=
  tableWeylMajorant_entries hT one hOne B₀ hB₀ x U hx v₀ _ e c upper le good

end PrimeFiltration
