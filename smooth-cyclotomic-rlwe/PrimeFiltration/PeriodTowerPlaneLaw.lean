import PrimeFiltration.PeriodTowerForwardEvents

namespace PrimeFiltration.OneField

open QL QL.P01 QL.Approx QL.Boot

/-- The mathematical written comparator checks every answer against the
canonical field, the scheduler query scale and the fixed tower quality. -/
def periodTowerPlaneAllowed (c : PeriodTowerPlaneData) (h : c.Valid)
    (Θ : ℕ) (pow : IsPow2 (Θ : ℚ)) : AllowedAnswers (writtenPlaneSig c.1) :=
  fun q a => WrittenPlaneReply.Correct (c.basis h) Θ pow
    (periodTowerQuality c.conductor (periodTowerPrimeBound c.conductor) : ℚ) q.2.1 a

theorem periodTowerPlaneAllowed_failure (c : PeriodTowerPlaneData) (h : c.Valid)
    (Θ : ℕ) (pow : IsPow2 (Θ : ℚ)) (t : Fin c.1 → ℚ)
    (μ : PMF (WrittenPlaneReply c.1))
    (law : μ ∈ (Laws.on (periodTowerPlaneAllowed c h Θ pow)) (writtenImprovementPlaneQuery Θ t)) :
    μ.prob {a | ¬ WrittenPlaneReply.Correct (c.basis h) Θ pow
      (periodTowerQuality c.conductor (periodTowerPrimeBound c.conductor) : ℚ) t a} ≤ 0 := by
  apply le_of_eq
  apply PMF.pr_eq_zero
  intro a ina wrong
  exact wrong (law a ((PMF.mem_support_iff μ a).1 ina))

/-- On a valid forwarded query the recursive contract is precisely
the comparator contract for the original written query. -/
theorem periodTowerPlaneAllowed_forward (c : PeriodTowerPlaneData) (h : c.Valid) {Θ k : ℕ}
    (pow : IsPow2 (Θ : ℚ)) (depth : periodTowerDepth c.1 = k)
    (q : WrittenShearQuery c.1) (valid : (periodTowerForwardData c.conductor Θ q).Valid) :
    (Laws.on (periodTowerCorrect k)) ⟨periodTowerForwardData c.conductor Θ q,valid,depth⟩ ⊆
      (Laws.on (periodTowerPlaneAllowed c h Θ pow)) q := by
  intro μ law a nz
  exact law a nz

end PrimeFiltration.OneField
