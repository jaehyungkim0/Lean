import PrimeFiltration.PeriodTowerInterface
import PrimeFiltration.PeriodImprovementTrialCost
import PrimeFiltration.PeriodTowerRealField

namespace PrimeFiltration.OneField

open QL Module NumberField
open IsCyclotomicExtension

variable {q : PeriodTowerPlaneData}

theorem periodTowerDataPrime (h : q.Valid) : Fact q.conductor.Prime := ⟨h.prime⟩

noncomputable abbrev PeriodTowerPlaneData.field (q : PeriodTowerPlaneData) (h : q.Valid) :=
  letI : Fact q.conductor.Prime := periodTowerDataPrime h
  periodTowerField q.conductor (CyclotomicField q.conductor ℚ) q.1

theorem periodTowerDataReal (h : q.Valid) : IsTotallyReal (q.field h) := by
  let : Fact q.conductor.Prime := periodTowerDataPrime h
  exact periodTowerField_totalReal h.odd (CyclotomicField q.conductor ℚ) h.degree_dvd

noncomputable def PeriodTowerPlaneData.basis (q : PeriodTowerPlaneData) (h : q.Valid) :
    Basis (Fin q.1) ℚ (q.field h) := by
  let : Fact q.conductor.Prime := periodTowerDataPrime h
  exact (periodCanonicalTowerPresentation h.odd h.degree_dvd).choose

noncomputable def PeriodTowerPlaneData.cells (q : PeriodTowerPlaneData) (h : q.Valid) :
    Fin q.1 → Finset (ZMod q.conductor) := by
  let : Fact q.conductor.Prime := periodTowerDataPrime h
  exact (periodCanonicalTowerPresentation h.odd h.degree_dvd).choose_spec.choose

theorem periodTowerData_presentation (h : q.Valid) :
    letI : Fact q.conductor.Prime := periodTowerDataPrime h
    IsPeriodPresentation (IsCyclotomicExtension.zeta q.conductor ℚ (CyclotomicField q.conductor ℚ))
      (q.field h) (q.basis h) (q.cells h) := by
  let : Fact q.conductor.Prime := periodTowerDataPrime h
  exact (periodCanonicalTowerPresentation h.odd h.degree_dvd).choose_spec.choose_spec.1

theorem periodTowerData_size (h : q.Valid) (a : Fin q.1) :
    (q.cells h a).card = finrank (q.field h) (CyclotomicField q.conductor ℚ) := by
  let : Fact q.conductor.Prime := periodTowerDataPrime h
  exact (periodCanonicalTowerPresentation h.odd h.degree_dvd).choose_spec.choose_spec.2.1 a

theorem periodTowerData_cells (h : q.Valid) :
    letI : Fact q.conductor.Prime := periodTowerDataPrime h
    writeCells (q.cells h) = periodTowerCells q.conductor q.1 := by
  let : Fact q.conductor.Prime := periodTowerDataPrime h
  exact (periodCanonicalTowerPresentation h.odd h.degree_dvd).choose_spec.choose_spec.2.2

def periodTowerDataCorrect (q : PeriodTowerPlaneData) (h : q.Valid) (a : WrittenPlaneReply q.1) : Prop :=
  WrittenPlaneReply.Correct (q.basis h) q.scale h.dyadic
    (periodTowerQuality q.conductor (periodTowerPrimeBound q.conductor) : ℚ) q.shear a

def periodTowerCorrect (k : ℕ) : AllowedAnswers (periodTowerSig k) :=
  fun q a => periodTowerDataCorrect q.1 q.2.1 a

/-- A single output exponent works for every permitted call, independent
of the tower level, conductor and precision. -/
theorem periodTowerCorrect_uniform :
    ∃ power : ℕ, ∀ q : PeriodTowerPlaneData, ∀ h : q.Valid, ∀ a : WrittenPlaneReply q.1,
      periodTowerDataCorrect q h a → writtenPlaneAnswers q.1 power q.query a := by
  let I := {q : PeriodTowerPlaneData // q.Valid}
  let Γ : Ctx := Ctx.given (fun i : I => i.1.query)
  let p (i : I) := i.1.conductor
  let n (i : I) := i.1.1
  let Θ (i : I) := i.1.scale
  let t (i : I) := i.1.shear
  let a (i : I) : ℚ := periodTowerQuality (p i) (periodTowerPrimeBound (p i))
  let H (i : I) := i.2
  let : ∀ i : I, Fact (p i).Prime := fun i => periodTowerDataPrime (H i)
  let : ∀ i : I, IsTotallyReal (i.1.field (H i)) := fun i => periodTowerDataReal (H i)
  have hq : Poly Γ fun i => i.1.query := Poly.given
  have hn := hq.snd.fst.un_dim
  have hsmall := periodTowerCorrect_small (Γ := Γ) (p := p) (n := n) (Θ := Θ)
    (ζ := fun i => IsCyclotomicExtension.zeta (p i) ℚ (CyclotomicField (p i) ℚ)) (F := fun i => i.1.field (H i))
    (θ := fun i => i.1.basis (H i)) (A := fun i => i.1.cells (H i)) (t := t) (a := a)
    (fun i => (H i).dyadic) hq hn
    (fun i => zeta_spec (p i) ℚ (CyclotomicField (p i) ℚ))
    (fun i => periodTowerData_presentation (H i)) (fun i => periodTowerData_size (H i))
    (fun i j => ((H i).reset.coord j).1) (fun i => (H i).conductor_le)
    (fun _ => Nat.cast_nonneg _) (fun i => by dsimp [a,p,Θ]; exact_mod_cast (H i).quality_le)
  obtain ⟨b,bpoly,le⟩ := hsmall
  obtain ⟨⟨c,e⟩,ce⟩ := bpoly.exists_lt
  refine ⟨c+e,fun q h a correct => ?_⟩
  let i : I := ⟨q,h⟩
  have start := (le i a correct).trans (ce i).le
  have pos : 2 ≤ 1+leafCount q.query := by
    have l := BinaryTree.size_pos (QL.enc q.query)
    change 0 < leafCount q.query at l
    omega
  unfold writtenPlaneAnswers
  exact start.trans (by
    change 2^c * (leafCount q.query+1)^e ≤ _
    rw [add_comm (leafCount q.query) 1, pow_add]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left pos _))

end PrimeFiltration.OneField
