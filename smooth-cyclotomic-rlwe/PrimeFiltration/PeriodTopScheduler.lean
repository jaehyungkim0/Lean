import PrimeFiltration.PeriodTopField
import PrimeFiltration.PeriodEncodedLatData
import PrimeFiltration.PeriodHigherRankOracleFiltrationCost
import PrimeFiltration.PeriodHigherRankOracleFiltrationEvents
import PrimeFiltration.PeriodTowerPlaneLaw

namespace PrimeFiltration.OneField

open QL QL.P01 QL.Approx QL.Boot QL.RankTwo NumberField Module

/-- The format presented to the filtration program is the public tuple.
The internal index records the predecessor of the positive field degree. -/
structure PeriodTopInput where
  conductor : ℕ
  degreePred : ℕ
  rank : ℕ
  cells : List (List ℕ)
  lattice : WrittenLattice (degreePred+1) rank

instance : Enc PeriodTopInput := ⟨fun x => enc (x.conductor,x.degreePred+1,x.rank,x.cells,x.lattice)⟩

structure PeriodTopFieldInput where
  input : PeriodTopInput
  prime : input.conductor.Prime
  odd : 2 < input.conductor
  degree_dvd : input.degreePred+1 ∣ (input.conductor-1)/2
  cells_eq : input.cells = periodTowerCells input.conductor (input.degreePred+1)
  rank_pos : 1 ≤ input.rank

namespace PeriodTopFieldInput

variable (x : PeriodTopFieldInput)

instance : Fact x.input.conductor.Prime := ⟨x.prime⟩

noncomputable abbrev field := PeriodTopField x.input.conductor (x.input.degreePred+1)

instance : IsTotallyReal x.field := periodTopField_totalReal x.odd x.degree_dvd

noncomputable abbrev basis : Basis (Fin (x.input.degreePred+1)) ℚ x.field :=
  periodTopBasis x.odd x.degree_dvd

noncomputable abbrev periodCells : Fin (x.input.degreePred+1) → Finset (ZMod x.input.conductor) :=
  periodTopCells x.odd x.degree_dvd

theorem periodCells_eq : writeCells x.periodCells = x.input.cells :=
  (periodTopPresentation_cells x.odd x.degree_dvd).trans x.cells_eq.symm

end PeriodTopFieldInput

structure PeriodTopInstance extends PeriodTopFieldInput where
  lattice : HermitianLattice toPeriodTopFieldInput.field (Fin input.rank)
  full : lattice.rank = input.rank
  written : IsEncodingOf toPeriodTopFieldInput.basis input.lattice lattice

namespace PeriodTopInstance

noncomputable abbrev F (x : PeriodTopInstance) := x.toPeriodTopFieldInput.field

instance (x : PeriodTopInstance) : Fact x.input.conductor.Prime := ⟨x.prime⟩

instance (x : PeriodTopInstance) : IsTotallyReal x.F := periodTopField_totalReal x.odd x.degree_dvd

noncomputable def latData (x : PeriodTopInstance) : LatData x.F (Fin x.input.rank) :=
  (periodEncodedLatData_exists x.toPeriodTopFieldInput.basis x.lattice x.input.lattice x.full x.written).choose

theorem latData_eq (x : PeriodTopInstance) : x.latData.lat = x.lattice :=
  (periodEncodedLatData_exists x.toPeriodTopFieldInput.basis x.lattice x.input.lattice x.full x.written).choose_spec

theorem latData_enc (x : PeriodTopInstance) :
    IsEncodingOf x.toPeriodTopFieldInput.basis x.input.lattice x.latData.lat := x.latData_eq.symm ▸ x.written

theorem ok (x : PeriodTopInstance) (rk : 2 ≤ x.input.rank) :
    ParOk (periodCalibration x.input.conductor (x.input.degreePred+1),x.input.rank,
      periodExactTolerance (x.input.degreePred+1)) := by
  apply periodSchedulerParOk x.prime.pos (Nat.succ_pos _) rk
  · unfold periodExactTolerance
    positivity
  · unfold periodExactTolerance
    have one : (1:ℚ) ≤ (x.input.degreePred+1 : ℕ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
    exact div_le_one_of_le₀ (by linarith) (by positivity)

noncomputable abbrev ζ (x : PeriodTopInstance) :=
  IsCyclotomicExtension.zeta x.input.conductor ℚ (CyclotomicField x.input.conductor ℚ)

theorem root (x : PeriodTopInstance) : IsPrimitiveRoot x.ζ x.input.conductor :=
  IsCyclotomicExtension.zeta_spec x.input.conductor ℚ (CyclotomicField x.input.conductor ℚ)

noncomputable def place (x : PeriodTopInstance) : Place x.F := Classical.choice inferInstance

noncomputable def callTheta (x : PeriodTopInstance) : ℕ :=
  periodSchedulerCallTheta x.input.conductor (x.input.degreePred+1) x.input.rank
    (periodExactTolerance (x.input.degreePred+1))

abbrev quality (x : PeriodTopInstance) : ℕ :=
  periodTowerQuality x.input.conductor (periodTowerPrimeBound x.input.conductor)

theorem quality_le (x : PeriodTopInstance) (rk : 2 ≤ x.input.rank) : x.quality ≤ x.callTheta :=
  periodTowerQuality_le_callTheta x.prime.pos (Nat.succ_pos _) (x.ok rk)

noncomputable def compareData (x : PeriodTopInstance) : PeriodTowerPlaneData :=
  ⟨x.input.degreePred+1,x.input.conductor,x.callTheta,0⟩

theorem compareData_valid (x : PeriodTopInstance) (rk : 2 ≤ x.input.rank) : x.compareData.Valid := by
  refine ⟨x.prime,x.odd,Nat.succ_pos _,x.degree_dvd,periodSchedulerCallTheta_pow (x.ok rk),
    (periodTowerQuality_ge x.prime.pos).trans (x.quality_le rk), x.quality_le rk,⟨rfl,rfl,?_⟩⟩
  intro i
  change |(0:ℚ)| ≤ 1 ∧ ∃ z : ℤ, (0:ℚ) = z*_
  exact ⟨by simp,⟨0,by simp⟩⟩

noncomputable def planeLaws (x : PeriodTopInstance) (rk : 2 ≤ x.input.rank) :
    Laws (writtenPlaneSig (x.input.degreePred+1)) :=
  .on (periodTowerPlaneAllowed x.compareData (x.compareData_valid rk) x.callTheta
    (periodSchedulerCallTheta_pow (x.ok rk)))

noncomputable def higher (x : PeriodTopInstance) (rk : 2 ≤ x.input.rank) :
    Alg (WrittenImprovementSig (x.input.degreePred+1)) (List (List (List ℤ))) :=
  periodHigherRankOracleFiltration (x.ok rk) x.odd x.root (periodTopPresentation x.odd x.degree_dvd)
    (periodTopPresentation_size x.odd x.degree_dvd) x.latData x.input.lattice x.latData_enc x.place x.quality

end PeriodTopInstance

end PrimeFiltration.OneField
