import PrimeFiltration.PeriodImprovementPlaneLine
import PrimeFiltration.PeriodIdealNorm

namespace PrimeFiltration.OneField

open QL QL.RankTwo Matrix NumberField Module

variable {p n : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {E : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ E} {A : Fin n → Finset (ZMod p)}

theorem writtenPlaneLineNorm_eq (hz : IsPrimitiveRoot ζ p)
    (pres : IsPeriodPresentation ζ E θ A) (size : ∀ i, (A i).card = finrank E K)
    (q : WrittenShearQuery n) (z : Fin n → ℚ) :
    let T := periodMultiplicationTable p (fun a => (A a).image ZMod.val)
    let v := ![θ.equivFun.symm z, (1 : E)]
    θ.equivFun.symm (writtenPlaneLineNorm T q z) =
      v ⬝ᵥ gram q.1 (θ.equivFun.symm q.2.1) *ᵥ v := by
  intro T v
  rw [dot_gram]
  unfold writtenPlaneLineNorm
  rw [map_add, map_smul, map_smul, Rat.smul_def, Rat.smul_def, decode_periodProduct hz pres size,
    decode_periodOne hz pres, map_sub, mul_one, Rat.cast_inv]
  simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one, one_div]

variable [IsTotallyReal E]

set_option maxHeartbeats 1800000 in
theorem writtenPlaneLineAccept_iff (hz : IsPrimitiveRoot ζ p)
    (pres : IsPeriodPresentation ζ E θ A) (size : ∀ i, (A i).card = finrank E K)
    (Θ : ℕ) (pol : IsPow2 (Θ : ℚ)) (t z : Fin n → ℚ) :
    let T := periodMultiplicationTable p (fun a => (A a).image ZMod.val)
    let S := Submodule.span E {![θ.equivFun.symm z, (1 : E)]}
    writtenPlaneLineAccept T (writtenImprovementPlaneQuery Θ t) z ↔
      (writtenImprovementPlaneRead θ Θ pol t).IsLine S := by
  intro T S
  let q := writtenImprovementPlaneRead θ Θ pol t
  let w := writtenImprovementPlaneQuery Θ t
  let y : Fin 2 → E := ![θ.equivFun.symm z, (1 : E)]
  let Y := q.lat.intersection S
  let X := writtenPlaneLineCoefficients T z
  let C := Matrix.of (rankBasis n X)
  let m := (periodRegular T (writtenPlaneLineNorm T w z)).det
  have ynz : y ≠ 0 := fun h => one_ne_zero (congrFun h 1)
  have span : Submodule.span E (Y : Set (Fin 2 → E)) = S := q.lat.span_saturatedCut S
  have rk : finrank E S = 1 := finrank_span_singleton ynz
  have ymem : y ∈ Submodule.span E (Y : Set (Fin 2 → E)) := by
    rw [span]
    exact Submodule.mem_span_singleton_self y
  have fgY : Y.FG := q.lat.fg_of_le (q.lat.intersection_le S)
  obtain ⟨I, hI, Yeq⟩ := exists_eq_idealLine fgY (q.lat.rk_saturatedCut S |>.trans rk) ymem ynz
  have memX (a : Fin n → ℚ) : a ∈ X ↔ θ.equivFun.symm a ∈ I := by
    let c := θ.equivFun.symm a
    have memI : c ∈ I ↔ c • y ∈ Y := by
      rw [Yeq]
      refine ⟨fun h => smul_mem_idealLine h _, ?_⟩
      rintro ⟨c',hc',hc⟩
      have same : c' = c := by
        have h := congrFun hc 1
        simpa [y] using h
      exact same ▸ hc'
    rw [memI]
    change a ∈ X ↔ c • y ∈ q.lat.intersection S
    rw [HermitianLattice.mem_intersection]
    have free := mem_plane q.r_pos q.t (z := c • y)
    change c • y ∈ q.lat.carrierModule ↔ _ at free
    rw [free]
    have inS : c • y ∈ S := Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    rw [and_iff_left inS, Fin.forall_fin_two]
    change a ∈ periodIntegerGroup n ∧ periodProduct T z a ∈ periodIntegerGroup n ↔
      IsIntegral ℤ (c * θ.equivFun.symm z) ∧ IsIntegral ℤ (c * 1)
    rw [periodIntegerGroup_mem, periodIntegerGroup_mem, periodCoordinateDenominators_eq_one hz pres,
      periodCoordinateDenominators_eq_one hz pres, decode_periodProduct hz pres size, mul_one, mul_comm (θ.equivFun.symm z)]
    exact and_comm
  have Xeq : X.map (θ.equivFun.symm.restrictScalars ℤ).toLinearMap = NumberFields.grp I := by
    ext x
    refine ⟨?_, ?_⟩
    · rintro ⟨a,ha,rfl⟩
      exact (memX a).1 ha
    · intro h
      refine ⟨θ.equivFun x, (memX _).2 ?_, θ.equivFun.symm_apply_apply x⟩
      rwa [θ.equivFun.symm_apply_apply]
  have normC : |C.det| = FractionalIdeal.absNorm I :=
    periodGroupDet_absNorm hz pres X ((Submodule.fg_span (Set.finite_range _)).inf_left) hI Xeq
  have normM : m = Algebra.norm ℚ (y ⬝ᵥ q.gram *ᵥ y) := by
    change (periodRegular T (writtenPlaneLineNorm T w z)).det = _
    rw [periodRegular_eq hz pres size, ← Algebra.norm_eq_matrix_det θ]
    exact congrArg (Algebra.norm ℚ) (writtenPlaneLineNorm_eq hz pres size w z)
  have detCalc (G : Matrix (Fin 2) (Fin 2) E) :
      (gramOn G.bilin (fun _ : Unit => y)).det = y ⬝ᵥ G *ᵥ y := by
    rw [det_unique]
    rfl
  have expDegree : Real.exp (-(2*(n : ℝ)*q.lat.metric.degree Y)) = ((C.det^2*m : ℚ) : ℝ) := by
    have expEq : Real.exp (-(2*(finrank ℚ E : ℝ)*q.lat.metric.degree Y)) =
        normDet q.gram (fun _ : Unit => I) (fun _ : Unit => y) :=
      (plane_over q.r_pos q.t).exp_deg_eq (Yeq ▸ isPseudoBasis_idealLine hI ynz)
    have dim : finrank ℚ E = n := by simpa using finrank_eq_card_basis θ
    rw [dim] at expEq
    have prod : (∏ _ : Unit, I) = I := by simp
    rw [expEq, normDet, prod, detCalc, ← normM, ← normC, sq_abs]
  have compare : C.det^2*m*q.x^n < 1 ↔ q.kappa < q.lat.metric.degree Y := by
    rw [← Rat.cast_lt (K := ℝ)]
    rw [Rat.cast_mul, Rat.cast_pow, Rat.cast_one, ← expDegree]
    have qpos : (0 : ℝ) < q.x := by exact_mod_cast (zero_lt_one.trans_le q.one_le_x)
    have expX : (q.x : ℝ)^n = Real.exp ((n : ℝ)*Real.log q.x) := by
      rw [Real.exp_nat_mul, Real.exp_log qpos]
    rw [expX, ← Real.exp_add, ← Real.exp_zero, Real.exp_lt_exp]
    have pos : (0 : ℝ) < 2*(n : ℝ) := by
      have dim : finrank ℚ E = n := by simpa using finrank_eq_card_basis θ
      rw [← dim]
      exact mul_pos two_pos (Nat.cast_pos.2 finrank_pos)
    have eq : -(2*(n : ℝ)*q.lat.metric.degree Y) + (n : ℝ)*Real.log q.x =
        (2*(n : ℝ))*(q.kappa - q.lat.metric.degree Y) := by unfold Query.kappa; ring
    rw [eq, ← sub_neg (a := q.kappa) (b := q.lat.metric.degree Y)]
    constructor
    · intro h
      by_contra! h'
      exact h.not_ge (mul_nonneg pos.le h')
    · intro h
      exact mul_neg_of_pos_of_neg pos h
  change C.det^2*m*q.x^n < 1 ↔ q.IsLine S
  exact compare.trans ⟨fun h => ⟨rk,h⟩, fun h => h.lt_deg⟩

end PrimeFiltration.OneField
