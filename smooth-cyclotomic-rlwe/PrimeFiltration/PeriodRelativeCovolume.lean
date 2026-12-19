import PrimeFiltration.PeriodRelativeRestriction
import QL.Lattice.Hermitian.Degree.Covolume

namespace PrimeFiltration.OneField

open QL Matrix Module NumberField

variable {F L I J : Type} [Field F] [Field L] [NumberField F] [NumberField L]
  [Algebra F L] [Fintype I] [Fintype J] [IsTotallyReal L] [IsTotallyReal F]

omit [IsTotallyReal F] in
private theorem periodRelativeTraceGram_bilinear (β : Basis J F (I → L)) (G : Matrix I I L)
    (v : Place F) (x y : I → L) :
    let a := v ∘ β.equivFun x
    let b := v ∘ β.equivFun y
    a ⬝ᵥ (periodRelativeTraceGram β G).map v *ᵥ b =
      (finrank F L : ℝ)⁻¹ * ∑ w ∈ v.above L, (w ∘ x) ⬝ᵥ G.map w *ᵥ (w ∘ y) := by
  intro a b
  rw [periodRelativeTraceGram_map, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Matrix.sum_mulVec,
    dotProduct_sum]
  congr 1
  refine Finset.sum_congr rfl fun w hw => ?_
  have h (z : I → L) : upAt β w *ᵥ (v ∘ β.equivFun z) = w ∘ z := by
    simpa only [LinearEquiv.symm_apply_apply] using periodRelativeTraceGram_up β v hw (β.equivFun z)
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, h, h]

omit [IsTotallyReal F] in
private theorem periodRelativeRestriction_inner (β : Basis J F (I → L))
    (M : HermitianLattice L I) (G : Matrix I I L) (hG : M.metric.Over G) (x y : I → L) :
    (periodRelativeRestriction β M G hG).metric.inner (β.equivFun x) (β.equivFun y) =
      M.metric.inner x y := by
  let : FiniteDimensional F L := FiniteDimensional.right ℚ F L
  have nF : (finrank ℚ F : ℝ) ≠ 0 := Nat.cast_ne_zero.2 finrank_pos.ne'
  have d : (finrank F L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 finrank_pos.ne'
  have hF : (periodRelativeRestriction β M G hG).metric.Over (periodRelativeTraceGram β G) :=
    Metric.over_ofE _ _
  have LHS (v : Place F) :
      (periodRelativeRestriction β M G hG).metric.bilinearAt v (β.equivFun x) (β.equivFun y) =
        (finrank F L : ℝ)⁻¹ * ∑ w ∈ v.above L, (w ∘ x) ⬝ᵥ G.map w *ᵥ (w ∘ y) := by
    rw [Metric.bilinearAt_real, hF v]
    exact periodRelativeTraceGram_bilinear β G v x y
  have RHS (v : Place L) :
      M.metric.bilinearAt v x y = (v ∘ x) ⬝ᵥ G.map v *ᵥ (v ∘ y) := by
    rw [Metric.bilinearAt_real, hG v]
    rfl
  simp only [Metric.inner_real, LHS, RHS]
  unfold mean
  rw [← Finset.mul_sum, Place.sum_sum_above, ← finrank_mul_finrank ℚ F L, Nat.cast_mul]
  field_simp

/-- Any finitely generated upper-field submodule has the same Euclidean
covolume in the restricted metric. -/
theorem periodRelativeRestriction_covol (β : Basis J F (I → L))
    (M : HermitianLattice L I) (G : Matrix I I L) (hG : M.metric.Over G)
    (X : Submodule (𝓞 L) (I → L)) (fg : X.FG) :
    (periodRelativeRestriction β M G hG).metric.covol (resMod β X) = M.metric.covol X := by
  let N := periodRelativeRestriction β M G hG
  let : Module.Finite ℤ X := finite_int_of_fg fg
  let e : X ≃ₗ[ℤ] resMod β X :=
    ((β.equivFun.restrictScalars (𝓞 F)).submoduleMap (X.restrictScalars (𝓞 F))).restrictScalars ℤ
  let b := Free.chooseBasis ℤ X
  classical
  refine (pow_left_inj₀ (N.metric.covol_pos (fg_resMod β fg)).le (M.metric.covol_pos fg).le two_ne_zero).1 ?_
  rw [N.metric.covol_sq (b.map e), M.metric.covol_sq b]
  apply congrArg Matrix.det
  apply Matrix.ext
  intro i j
  exact periodRelativeRestriction_inner β M G hG (b i) (b j)

/-- The shift is the difference of the two normalized integer covolumes. -/
noncomputable def periodRelativeCovolShift (F L : Type) [Field F] [Field L] [NumberField F] [NumberField L] : ℝ :=
  Real.log (intCovol F) / finrank ℚ F - Real.log (intCovol L) / finrank ℚ L

/-- Restriction shifts the slope of every nonzero finitely generated
upper-field submodule by the same scalar. -/
theorem periodRelativeRestriction_slope (β : Basis J F (I → L))
    (M : HermitianLattice L I) (G : Matrix I I L) (hG : M.metric.Over G)
    (X : Submodule (𝓞 L) (I → L)) (fg : X.FG) (nz : X ≠ ⊥) :
    (periodRelativeRestriction β M G hG).metric.submoduleSlope (resMod β X) =
      M.metric.submoduleSlope X + periodRelativeCovolShift F L := by
  let : FiniteDimensional F L := FiniteDimensional.right ℚ F L
  have rk : moduleRank (resMod β X) = finrank F L * moduleRank X := by
    rw [moduleRank, span_resMod, finrank_resSpace, moduleRank]
  have nF : (finrank ℚ F : ℝ) ≠ 0 := Nat.cast_ne_zero.2 finrank_pos.ne'
  have d : (finrank F L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 finrank_pos.ne'
  have r : (moduleRank X : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (mt moduleRank_eq_zero_iff.1 nz)
  unfold Metric.submoduleSlope periodRelativeCovolShift
  rw [Metric.deg_eq_covol _ (fg_resMod β fg), Metric.deg_eq_covol _ fg,
    periodRelativeRestriction_covol β M G hG X fg, rk, Nat.cast_mul, ← finrank_mul_finrank ℚ F L, Nat.cast_mul]
  field_simp
  ring

end PrimeFiltration.OneField
