import PrimeFiltration.PeriodImprovementPlaneLineSpec
import QL.Lattice.Hermitian.Degree.TopPower

namespace PrimeFiltration.OneField

open QL QL.RankTwo Matrix NumberField Module

variable {E : Type} [Field E] [NumberField E] [IsTotallyReal E]

theorem periodPlaneVertical_degree (q : Query E) :
    q.lat.metric.degree (q.lat.intersection (Submodule.span E {(![1,0] : Fin 2 → E)})) =
      -Real.log q.r / 2 := by
  let y : Fin 2 → E := ![1,0]
  let S := Submodule.span E {y}
  have ynz : y ≠ 0 := fun e => one_ne_zero (congrFun e 0)
  have line : q.lat.intersection S = idealLine 1 y := by
    ext x
    rw [HermitianLattice.mem_intersection, mem_idealLine]
    have free := mem_plane q.r_pos q.t (z := x)
    change x ∈ q.lat.carrierModule ↔ _ at free
    rw [free]
    constructor
    · rintro ⟨int, mem⟩
      obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.1 mem
      have aEq : a = x 0 := by simpa [y] using congrFun ha 0
      exact ⟨a, isIntegral_iff_mem_one.1 (aEq ▸ int 0), ha⟩
    · rintro ⟨a,int,rfl⟩
      refine ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)⟩
      · simpa [y] using isIntegral_iff_mem_one.2 int
      · simpa [y] using (isIntegral_zero : IsIntegral ℤ (0 : E))
  have logNorm (v : Place E) : Real.log (q.lat.metric.normAt v y) = Real.log q.r / 2 := by
    rw [eq_div_iff two_ne_zero, mul_comm, ← Nat.cast_ofNat, ← Real.log_pow, Metric.normAt_sq]
    change Real.log ((plane q.r_pos q.t).metric.squaredNormAt v y) = _
    rw [(plane_over q.r_pos q.t).squaredNormAt_eq, dot_gram]
    simp [y]
  change q.lat.metric.degree (q.lat.intersection S) = _
  rw [line, Metric.deg_idealLine _ one_ne_zero ynz]
  simp [logNorm, mean_const, neg_div]

/-- Every correct plane line for (r\ge1) has a unique finite slope. -/
theorem periodPlaneLine_hasSlope (q : Query E) (hr : 1 ≤ q.r)
    {S : Submodule E (Fin 2 → E)} (h : q.IsLine S) :
    ∃! z : E, S = Submodule.span E {![z, 1]} := by
  obtain ⟨y, ynz, rfl⟩ := exists_eq_span_singleton h.finrank_eq
  have h1 : y 1 ≠ 0 := by
    intro zero
    have y0 : y 0 ≠ 0 := fun h0 => ynz (funext (Fin.forall_fin_two.2 ⟨h0,zero⟩))
    have eq : y = y 0 • (![1,0] : Fin 2 → E) := by
      funext i
      fin_cases i <;> simp [zero]
    have vert : Submodule.span E {y} = Submodule.span E {(![1,0] : Fin 2 → E)} := by
      rw [eq, Submodule.span_singleton_smul_eq y0.isUnit]
    have deg := h.lt_deg
    rw [vert, periodPlaneVertical_degree] at deg
    have log_nonneg : 0 ≤ Real.log (q.r : ℝ) := Real.log_nonneg (by exact_mod_cast hr)
    linarith [q.kappa_nonneg]
  let z := y 0/y 1
  have yEq : y = y 1 • (![z,1] : Fin 2 → E) := by
    funext i
    fin_cases i
    · change y 0 = y 1 * (y 0/y 1)
      field_simp
    · simp
  have span : Submodule.span E {y} = Submodule.span E {![z,1]} := by
    rw [yEq, Submodule.span_singleton_smul_eq h1.isUnit]
  refine ⟨z, span, fun z' hspan => ?_⟩
  have mem : (![z', 1] : Fin 2 → E) ∈ Submodule.span E {![z,1]} :=
    (hspan.symm.trans span) ▸ Submodule.mem_span_singleton_self _
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.1 mem
  have ha1 : a = 1 := by simpa using congrFun ha 1
  exact (by simpa [ha1] using congrFun ha 0 : z = z').symm

end PrimeFiltration.OneField
