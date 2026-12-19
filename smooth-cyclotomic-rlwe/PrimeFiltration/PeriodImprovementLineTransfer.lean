import PrimeFiltration.PeriodImprovementShearIsometry
import PrimeFiltration.PeriodImprovementLineGeometry

namespace PrimeFiltration.OneField

open QL QL.RankTwo Matrix NumberField Module

variable {E : Type} [Field E] [NumberField E] [IsTotallyReal E]

/-- A correct rounded line gives a high-degree line for the unrounded
shear, including after undoing the integral reduction. -/
theorem periodRoundedLine_hasOriginalLine (q : Query E) {t u a : E}
    (integral : IsIntegral ℤ a) (shift : u = t+a)
    (near : TotLe (((2/3 : ℚ) : E) • RankTwo.gram q.r t) q.gram)
    {S : Submodule E (Fin 2 → E)} (h : q.IsLine S) :
    let original : Query E := {q with t := u}
    ∃ L : original.lat.Saturated, moduleRank L.1 = 1 ∧
      q.kappa - Real.log (3/2)/2 ≤ original.lat.metric.degree L.1 := by
  subst u
  intro original
  let exactQuery : Query E := {q with t := t}
  let L := exactQuery.lat.saturatedCut S
  have rank : moduleRank L.1 = 1 := (exactQuery.lat.rk_saturatedCut S).trans h.finrank_eq
  have degree := periodPlaneDegree_transfer q.r_pos near h.finrank_eq
  change q.lat.metric.degree (q.lat.intersection S) ≤
    exactQuery.lat.metric.degree L.1 + Real.log (3/2)/2 at degree
  have bound : q.kappa - Real.log (3/2)/2 ≤ exactQuery.lat.metric.degree L.1 := by
    linarith [h.lt_deg.trans_le degree]
  exact periodShearPlane_hasLine exactQuery integral L rank bound

end PrimeFiltration.OneField
