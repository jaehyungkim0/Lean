import PrimeFiltration.PeriodImprovementPullbackGeometry
import QL.Lattice.Hermitian.Degree.Scaling
import QL.Lattice.Hermitian.Degree.Laws

namespace PrimeFiltration.OneField

open QL QL.RankTwo QL.Descent Matrix NumberField Module
open scoped MatrixOrder

variable {E I : Type} [Field E] [NumberField E] [IsTotallyReal E] [Fintype I] [DecidableEq I]

theorem periodPlaneDegree_transfer {r : ℚ} (hr : 0 < r) {t t' : E}
    (h : TotLe (((2/3 : ℚ) : E) • RankTwo.gram r t) (RankTwo.gram r t'))
    {S : Submodule E (Fin 2 → E)} (hS : finrank E S = 1) :
    (plane hr t').metric.degree ((plane hr t').intersection S) ≤
      (plane hr t).metric.degree ((plane hr t).intersection S) + Real.log (3/2) / 2 := by
  let X := (plane hr t).intersection S
  have fg := (plane hr t).fg_of_le ((plane hr t).intersection_le S)
  have rk : moduleRank X = 1 := ((plane hr t).rk_saturatedCut S).trans hS
  have sq_le (v : Place E) (x : Fin 2 → E) :
      2/3 * (plane hr t).metric.squaredNormAt v x ≤ (plane hr t').metric.squaredNormAt v x := by
    rw [(plane_over hr t).squaredNormAt_eq, (plane_over hr t').squaredNormAt_eq, map_form, map_form]
    simpa [quad_apply, smul_mulVec] using quad_mono (smul_totLe_iff.1 h v) (atPlace v x)
  have same : (plane hr t').intersection S = X :=
    Submodule.ext fun _ => by simp only [X, HermitianLattice.mem_intersection, mem_plane]
  rw [same]
  calc
    _ ≤ ((plane hr t).metric.smul (fun _ => 2/3) fun _ => by norm_num).degree X := by
      refine Metric.deg_anti _ fg fun v x _ => ?_
      rw [Metric.squaredNormAt, Metric.squaredNormOver_smul_metric, ← Metric.squaredNormAt]
      exact sq_le v x
    _ = _ := by
      rw [Metric.deg_smul _ fg, rk, mean_const, ← inv_div 3 2, Real.log_inv]
      ring

private theorem periodPlaneDistinctDegrees {r : ℚ} (hr : 0 < r) {t : E}
    {L W : (plane hr t).Saturated} (hL : moduleRank L.1 = 1) (hW : moduleRank W.1 = 1)
    (distinct : ¬ L ≤ W) : (plane hr t).metric.degree L.1 + (plane hr t).metric.degree W.1 ≤ 0 := by
  have mono := (plane hr t).degree.rk_strictMono
  have inf : L ⊓ W = ⊥ :=
    Sat.ext (moduleRank_eq_zero_iff.1 (Nat.lt_one_iff.1 ((mono (inf_lt_left.2 distinct)).trans_eq hL)))
  have sup : L ⊔ W = ⊤ := by
    by_contra ne
    have one_lt := hW.symm.trans_lt (mono (right_lt_sup.2 distinct))
    have lt_two := (mono (lt_top_iff_ne_top.2 ne)).trans_eq (rk_plane hr t)
    omega
  have h := (plane hr t).deg_add_deg_le L W
  rw [inf, sup, Sat.coe_bot, Metric.deg_bot, Sat.coe_top, zero_add] at h
  exact h.trans_eq (deg_plane hr t)

omit [NumberField E] [IsTotallyReal E] [DecidableEq I] in
private theorem periodRankOneMap_ne_zero {f : Matrix (Fin 2) I E}
    {Y : Submodule (𝓞 E) (I → E)} (rank : moduleRank Y = 1)
    {L : Submodule (𝓞 E) (Fin 2 → E)} (h : ¬imageUnder f Y ≤ L) :
    ∀ x ∈ Y, f *ᵥ x = 0 → x = 0 := by
  intro x hx fx
  by_contra nz
  refine h ?_
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1
    ((eq_span_singleton_of_mem_of_finrank_eq_one rank (Submodule.subset_span hx) nz).le
      (Submodule.subset_span hz))
  change f *ᵥ _ ∈ _
  rw [mulVec_smul, fx, smul_zero]
  exact zero_mem _

set_option maxHeartbeats 1500000 in
omit [DecidableEq I] in
/-- A short pullback onto a distinct plane line gives the upper bound
on the sum of the two degrees. -/
theorem periodPlanePullbackLine_degrees {S : NLat E I}
    {r y z b : ℚ} (hr : 0 < r) (hy : 0 < y)
    (norm : r*y^2+z^2/r ≤ b)
    {ξ χ : I → E} {t : E}
    (hξ : ξ ∈ dualModule S.carrierModule) (hχ : χ ∈ dualModule S.carrierModule)
    (eta_bound : ∀ v, supFun (S.P v) (atPlace v (ξ-t • χ)) ≤ y)
    (chi_bound : ∀ v, supFun (S.P v) (atPlace v χ) ≤ z)
    {Y : S.Saturated} (rank : moduleRank Y.1 = 1) (real : S.SpannedByReal Y.1)
    {W : (plane hr t).Saturated} (rankW : moduleRank W.1 = 1)
    (hne : ¬imageUnder (periodPlaneMap ξ χ) Y.1 ≤ W.1) :
    S.metric.degree Y.1 + (plane hr t).metric.degree W.1 ≤ Real.log (b : ℝ)/2 := by
  let f := periodPlaneMap ξ χ
  let P := plane hr t
  have bpos : (0 : ℝ) < b := Rat.cast_pos.2 (lt_of_lt_of_le (by positivity) norm)
  have sq (v : Place E) (x : I → E) (hx : x ∈ Y.1) :
      P.metric.squaredNormAt v (f *ᵥ x) ≤ (b : ℝ)*S.metric.squaredNormAt v x := by
    change (plane hr t).metric.squaredNormAt v (f *ᵥ x) ≤ _
    rw [(plane_over hr t).squaredNormAt_eq, S.over.squaredNormAt_eq, ← form_pull,
      periodPlaneMap_gram, map_form, map_form]
    refine real.le (fun u hu => le_trans ?_ (Rat.cast_le.2 norm))
      (atPlace_mem_spanAt (Submodule.subset_span hx) v)
    rw [Matrix.map_add _ (map_add v), QL.map_ratCast_smul, QL.map_ratCast_smul, map_sqf, map_sqf,
      map_add, Pi.add_apply, hermitianProduct_smul, hermitianProduct_smul, hermitianProduct_vecMulVec,
      hermitianProduct_vecMulVec]
    push_cast
    rw [one_div, inv_mul_eq_div]
    gcongr
    exacts [(le_supFun (S.compact v) _ hu).trans (eta_bound v),
      (le_supFun (S.compact v) _ hu).trans (chi_bound v)]
  have map_le : imageUnder f Y.1 ≤ P.carrierModule := by
    rintro _ ⟨x,hx,rfl⟩
    exact (mem_plane hr t).2 (Fin.forall_fin_two.2 ⟨hξ x (Y.2.le hx),hχ x (Y.2.le hx)⟩)
  have inj := periodRankOneMap_ne_zero rank hne
  have contraction := S.metric.deg_le_deg_imageUnder (S.fg_of_le Y.2.le) inj P.metric
    (u := fun _ => b) (fun _ => bpos) sq
  rw [rank, mean_const, Nat.cast_one, one_mul] at contraction
  let L := P.saturationOf (imageUnder f Y.1)
  have rankL : moduleRank L.1 = 1 := by rw [HermitianLattice.rk_satOf _ map_le, rk_imageUnder inj, rank]
  have deg_le : S.metric.degree Y.1 - Real.log b / 2 ≤ P.metric.degree L.1 :=
    (sub_le_iff_le_add.2 contraction).trans (HermitianLattice.deg_le_satOf _ map_le)
  have add_le : P.metric.degree L.1 + P.metric.degree W.1 ≤ 0 :=
    periodPlaneDistinctDegrees hr rankL rankW fun e => hne ((le_satOf map_le).trans e)
  linarith

end PrimeFiltration.OneField
