import PrimeFiltration.PeriodImprovementPlaneLineSpec
import PrimeFiltration.PeriodRelativeLine
import PrimeFiltration.PeriodTowerThreshold

namespace PrimeFiltration.OneField

open QL QL.RankTwo Matrix Module NumberField

variable {E : Type} [Field E] [NumberField E] [IsTotallyReal E]

/-- The horizontal coordinate line has nonpositive degree when r is at
least one. -/
theorem periodQuery_axis_degree (q : Query E) (r1 : 1 ≤ q.r) :
    q.lat.metric.degree (q.lat.intersection (Submodule.span E {![1,0]})) ≤ 0 := by
  let e : Fin 2 → E := ![1,0]
  have ene : e ≠ 0 := fun eq => one_ne_zero (congrFun eq 0)
  have eq : q.lat.intersection (Submodule.span E {e}) = idealLine (1 : FractionalIdealOf E) e := by
    ext y
    rw [HermitianLattice.mem_intersection]
    constructor
    · rintro ⟨mem,span⟩
      obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.1 span
      have ha : IsIntegral ℤ a := by
        simpa [e, Pi.smul_apply, Algebra.smul_def] using (mem_plane q.r_pos q.t).1 mem 0
      exact smul_mem_idealLine (isIntegral_iff_mem_one.1 ha) _
    · rintro ⟨a,ha,rfl⟩
      refine ⟨(mem_plane q.r_pos q.t).2 ?_,Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)⟩
      intro i
      fin_cases i
      · simpa [e, Pi.smul_apply, Algebra.smul_def] using isIntegral_iff_mem_one.2 ha
      · simpa [e, Pi.smul_apply] using (isIntegral_zero : IsIntegral ℤ (0 : E))
  rw [show ![1,0] = e from rfl, eq, Metric.deg_idealLine _ one_ne_zero ene,
    map_one, Rat.cast_one, Real.log_one, neg_zero, zero_div, zero_sub]
  refine neg_nonpos.2 (mean_nonneg fun v => Real.log_nonneg ?_)
  have norm : q.lat.metric.normAt v e ^ 2 = (q.r : ℝ) := by
    rw [Metric.normAt_sq]
    change (plane q.r_pos q.t).metric.squaredNormAt v e = (q.r : ℝ)
    rw [(plane_over q.r_pos q.t).squaredNormAt_eq, dot_gram]
    simp [e]
  have n0 := (q.lat.metric.normAt_pos v ene).le
  have r1' : (1 : ℝ) ≤ q.r := by exact_mod_cast r1
  nlinarith

/-- A nonzero vector of a validated positive line gives the required
written slope after dividing by its second coordinate. -/
theorem periodQuery_line_slope (q : Query E) (r1 : 1 ≤ q.r)
    (S : Submodule E (Fin 2 → E)) (valid : q.IsLine S) {y : Fin 2 → E}
    (mem : y ∈ S) (nz : y ≠ 0) :
    y 1 ≠ 0 ∧ q.IsLine (Submodule.span E {![y 0 / y 1, 1]}) := by
  have span : Submodule.span E {y} = S := by
    have le : Submodule.span E {y} ≤ S := (Submodule.span_singleton_le_iff_mem _ _).2 mem
    exact Submodule.eq_of_le_of_finrank_le le (valid.finrank_eq.trans (finrank_span_singleton nz).symm).le
  have nonzero : y 1 ≠ 0 := by
    intro bad
    have ne0 : y 0 ≠ 0 := by
      intro zero
      apply nz
      funext i
      fin_cases i <;> assumption
    have shape : y = (y 0) • (![1,0] : Fin 2 → E) := by
      funext i
      fin_cases i <;> simp [bad]
    have same : S = Submodule.span E {![1,0]} := by
      rw [← span, shape, Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.2 ne0)]
    exact ((q.kappa_nonneg.trans_lt (same ▸ valid.lt_deg)).not_ge (periodQuery_axis_degree q r1))
  have direction : (![y 0 / y 1, 1] : Fin 2 → E) = (y 1)⁻¹ • y := by
    funext i
    fin_cases i
    · simp [div_eq_mul_inv, mul_comm]
    · simp [nonzero]
  refine ⟨nonzero,?_⟩
  rw [direction, Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.2 (inv_ne_zero nonzero)), span]
  exact valid

end PrimeFiltration.OneField
