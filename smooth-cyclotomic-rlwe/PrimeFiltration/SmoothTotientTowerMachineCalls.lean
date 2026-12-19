import PrimeFiltration.SmoothTotientTowerMachineCompile

namespace PrimeFiltration

open QL QL.P01 QL.Boot QL.Approx Matrix Module NumberField OneField

namespace SmoothTowerMachineQuery

variable {j : ℕ}

noncomputable def callScale (q : SmoothTowerMachineQuery (j+1)) :=
  primePowerCallTheta q.origin.cap q.origin.conductor (q.origin.index j+1) (2*q.lattice.1) 1

noncomputable def sampleRank (q : SmoothTowerMachineQuery (j+1)) :=
  periodSchedulerSamplingRank (q.origin.index j+1) (2*q.lattice.1) (setting q.parOk).D

/-- Recursive calls keep their field data and use the child scheduler's
fixed scale. All Gaussian queries satisfy the scheduler's rank bound. -/
theorem body_asks (q : SmoothTowerMachineQuery (j+1)) (cs : ℕ) :
    (q.body).Asks ((baseAns cs).add SmoothTowerMachineQuery.correct)
      (Sum.elim (OnInstance q.sampleRank) fun r =>
        r.origin = q.origin ∧ r.1.1 = q.origin.index j+1 ∧ r.1.scale = q.callScale) := by
  have own := smoothTowerBody_asks q.origin.primitive q.origin.large (q.origin.included j)
    (q.origin.basis j) (q.origin.basis_value j) q.basis q.basis_localizes
    (q.origin.basis_short j) ((q.origin.index_succ j).trans_le (q.origin.dimensions j).2)
    q.short_basis (q.origin.coordinates j) (q.origin.basis_coordinates j)
    q.unit q.unit_eq (q.origin.unit j) (q.origin.basis_unit j) q.products (q.origin.basis_product j)
    q.childEmbedding_correct (Classical.choice inferInstance) q.read (baseAns cs) q.parOk (q.origin.relative j)
  refine Alg.Asks.subst_asked (t := q.localBody) (h := smoothTowerMachineForward q.origin j q.childLevel)
    (fun a _ => smoothTowerMachineForward_sure cs q.origin j q.childLevel a) ?_
  intro a reached
  have reached := own a reached
  cases a with
  | inl a => exact Alg.Asks.ask reached
  | inr a =>
    exact Alg.Asks.ask ⟨packMachinePlane_origin _ _ _ _ _ a, rfl, reached⟩

end SmoothTowerMachineQuery

end PrimeFiltration
