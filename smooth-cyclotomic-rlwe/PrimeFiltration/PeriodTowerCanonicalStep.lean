import PrimeFiltration.PeriodTowerSemantics
import PrimeFiltration.PeriodTowerProper
import PrimeFiltration.PeriodTowerChildReplyCost

namespace PrimeFiltration.OneField

open QL QL.Approx QL.Boot Module NumberField

/-- The child scheduler is indexed by the predecessor of the absolute
child degree so that its positive degree is available in the type. -/
def periodTowerChildIndex (m : ℕ) : ℕ := periodTowerNextDegree m - 1

theorem periodTowerChildIndex_degree {m : ℕ} (hm : 1 < m) :
    periodTowerChildIndex m + 1 = periodTowerNextDegree m := by
  have pos := (periodTowerNextDegree_spec hm).2.1
  unfold periodTowerChildIndex
  omega

theorem periodTowerProper_degree {k : ℕ} (q : PeriodTowerQuery (k+1)) : 1 < q.1.1 := by
  have pos := q.2.1.degree_pos
  by_contra! h
  have e := (periodTowerDepth_zero pos).2 (by omega)
  rw [q.2.2] at e
  omega

/-- The child field is independent of its query shear and scale. This
representative uses the parent's valid scale and zero shear. -/
def periodTowerChildFieldData (q : PeriodTowerPlaneData) : PeriodTowerPlaneData :=
  ⟨periodTowerChildIndex q.1+1,q.conductor,q.scale,0⟩

theorem periodTowerChildFieldData_valid {q : PeriodTowerPlaneData}
    (h : q.Valid) (hm : 1 < q.1) : (periodTowerChildFieldData q).Valid := by
  have mul := (periodTowerNextDegree_spec hm).2.2.2
  have dv : periodTowerChildIndex q.1 + 1 ∣ q.1 := by
    rw [periodTowerChildIndex_degree hm]
    exact ⟨q.1.minFac,mul.symm⟩
  refine ⟨h.prime,h.odd,Nat.succ_pos _,dv.trans h.degree_dvd,h.dyadic,h.conductor_le,h.quality_le,
    ⟨rfl,rfl,?_⟩⟩
  intro i
  change |(0 : ℚ)| ≤ 1 ∧ ∃ z : ℤ, (0 : ℚ) = z*_
  exact ⟨by simp,⟨0,by simp⟩⟩

theorem periodTowerChildFieldData_depth {k : ℕ} (q : PeriodTowerQuery (k+1)) :
    periodTowerDepth (periodTowerChildFieldData q.1).1 = k := by
  change periodTowerDepth (periodTowerChildIndex q.1.1+1) = k
  rw [periodTowerChildIndex_degree (periodTowerProper_degree q)]
  exact Nat.add_right_cancel ((periodTowerDepth_next (periodTowerProper_degree q)).symm.trans q.2.2)

theorem periodTowerChildFieldData_incl {q : PeriodTowerPlaneData} (h : q.Valid) (hm : 1 < q.1) :
    (periodTowerChildFieldData q).field (periodTowerChildFieldData_valid h hm) ≤ q.field h := by
  let : Fact q.conductor.Prime := periodTowerDataPrime h
  change periodTowerField q.conductor (CyclotomicField q.conductor ℚ) (periodTowerChildIndex q.1+1) ≤ q.field h
  have dim : finrank ℚ (q.field h) = q.1 := (finrank_eq_card_basis (q.basis h)).trans (Fintype.card_fin _)
  apply periodTowerField_le_of_dvd
  rw [dim,periodTowerChildIndex_degree hm]
  exact ⟨q.1.minFac,(periodTowerNextDegree_spec hm).2.2.2.symm⟩

theorem periodTowerChildFieldData_relative {q : PeriodTowerPlaneData} (h : q.Valid) (hm : 1 < q.1) :
    letI : Fact q.conductor.Prime := periodTowerDataPrime h
    let F := periodTowerField q.conductor (CyclotomicField q.conductor ℚ) (periodTowerChildIndex q.1+1)
    let L := periodTowerField q.conductor (CyclotomicField q.conductor ℚ) q.1
    letI : Algebra F L := (IntermediateField.inclusion (show F ≤ L from periodTowerChildFieldData_incl h hm)).toRingHom.toAlgebra
    finrank F L = q.1.minFac := by
  let : Fact q.conductor.Prime := periodTowerDataPrime h
  let F := periodTowerField q.conductor (CyclotomicField q.conductor ℚ) (periodTowerChildIndex q.1+1)
  let L := periodTowerField q.conductor (CyclotomicField q.conductor ℚ) q.1
  let : Algebra F L := (IntermediateField.inclusion (show F ≤ L from periodTowerChildFieldData_incl h hm)).toRingHom.toAlgebra
  let : IsScalarTower ℚ F L := IsScalarTower.of_algHom (IntermediateField.inclusion (show F ≤ L from periodTowerChildFieldData_incl h hm))
  have low : finrank ℚ F = periodTowerChildIndex q.1+1 :=
    (finrank_eq_card_basis ((periodTowerChildFieldData q).basis (periodTowerChildFieldData_valid h hm))).trans
      (Fintype.card_fin _)
  have up : finrank ℚ L = q.1 := (finrank_eq_card_basis (q.basis h)).trans (Fintype.card_fin _)
  have e := finrank_mul_finrank ℚ F L
  change finrank F L = q.1.minFac
  rw [low,up,periodTowerChildIndex_degree hm] at e
  exact Nat.eq_of_mul_eq_mul_left (periodTowerNextDegree_spec hm).2.1 (e.trans (periodTowerNextDegree_spec hm).2.2.2.symm)

theorem periodTowerChildFieldData_relative_bound {q : PeriodTowerPlaneData} (h : q.Valid) (hm : 1 < q.1) :
    q.1.minFac ≤ periodTowerPrimeBound q.conductor :=
  periodTowerPrimeBound_ge h.odd (periodTowerNextDegree_spec hm).1
    ((Nat.minFac_dvd _).trans h.degree_dvd)

end PrimeFiltration.OneField
