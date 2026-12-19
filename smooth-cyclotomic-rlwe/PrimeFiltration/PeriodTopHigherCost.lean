import PrimeFiltration.PeriodTopHigherContract
import PrimeFiltration.PeriodTowerProperBody

namespace PrimeFiltration.OneField

open QL QL.P01 QL.Approx QL.Boot NumberField Module
open scoped ENNReal

set_option maxRecDepth 2000 in
set_option maxHeartbeats 6000000 in
theorem periodTopHigher_vegas_notes {Γ : Ctx} (cs : ℕ) {x : Γ.ι → PeriodTopInstance}
    (rk : ∀ i, 2 ≤ (x i).input.rank)
    (hp : PolyU Γ fun i => (x i).input.conductor)
    (hn : PolyU Γ fun i => (x i).input.degreePred)
    (hδ : PolyU Γ fun i => (x i).input.rank)
    (hx : Poly Γ fun i => (x i).input.lattice)
    (space : Roomy Γ (fun i => (x i).input.rank) fun i => (periodSchedulerSetting ((x i).ok (rk i))).D)
    (matrixRoom : PBd Γ fun i => (x i).input.conductor ^ ((x i).input.rank*(x i).input.rank)) :
    Vegas Γ (fun i => (QL.gaussian cs).add (periodTowerCorrect (x i).stage))
      (fun i => (x i).openHigher (rk i))
      (fun i => IsFiltrationOver (x i).toPeriodTopFieldInput.basis (x i).input.lattice (x i).lattice) 1 ∧
    ∃ N, PBd Γ N ∧ ∀ i,
      ((x i).openHigher (rk i)).Notes ((QL.gaussian cs).add (periodTowerCorrect (x i).stage)).ans
        (fun v => v.size ≤ N i) := by
  obtain ⟨power,sizeBound⟩ := periodTowerCorrect_uniform
  let p i := (x i).input.conductor
  let n i := (x i).input.degreePred
  let δ i := (x i).input.rank
  let data i := (x i).input.lattice
  let η i := periodExactTolerance (n i+1)
  let scale (i : Γ.ι) : ℚ := (x i).quality
  let ok i := (x i).ok (rk i)
  let K i := CyclotomicField (p i) ℚ
  let F i := PeriodTopField (p i) (n i+1)
  let θ i := (x i).toPeriodTopFieldInput.basis
  let A i := (x i).toPeriodTopFieldInput.periodCells
  let prime (i : Γ.ι) := show Fact (p i).Prime from ⟨(x i).prime⟩
  let cycl i := periodCyclotomicField_rat (p i)
  let field (i : Γ.ι) : Field (K i) := inferInstance
  let number (i : Γ.ι) := CyclotomicField.instNumberField (p i) ℚ
  let real i := periodTopField_totalReal (x i).odd (x i).degree_dvd
  let g i := (x i).higher (rk i)
  let h i := (x i).openHigher (rk i)
  let Θ i := (x i).callTheta
  let D i := (x i).samplingDim (rk i)
  let f i := periodTowerForward (n := n i+1) (p i) (Θ i) (x i).stage
  let ans i := (baseAns cs).add (writtenPlaneAnswers (n i+1) power)
  let ans' i := (baseAns cs).add (periodTowerCorrect (x i).stage)
  let fdom i := (x i).higher_abides (rk i) (ans i)
  have hN : PolyU Γ fun i => n i+1 := hn.un_add (Poly.un_const 1)
  have hη : Poly Γ η := (Poly.const (1:ℚ)).rat_div ((Poly.const 4).rat_mul hN.toPoly.rat_natCast)
  have hCells : Poly Γ fun i => writeCells (A i) := (periodTowerCells_poly hp hN).congr
    fun i => (periodTopPresentation_cells (x i).odd (x i).degree_dvd).symm
  have hΘ : Poly Γ Θ := periodSchedulerCallTheta_poly (periodSchedulerSetting_poly hp hN hδ hη ok space).2.2.2
  have hScale : Poly Γ scale := (periodTowerQuality_poly hp.toPoly (periodTowerPrimeBound_poly hp)).rat_natCast
  have lo (i : Γ.ι) : 1 ≤ scale i := by
    change (1:ℚ) ≤ ((x i).quality:ℚ)
    exact_mod_cast (x i).quality_pos
  have hi (i : Γ.ι) : scale i ≤ Θ i := by
    change ((x i).quality : ℚ) ≤ ((x i).callTheta : ℚ)
    exact_mod_cast (x i).quality_le (rk i)
  have pres i := periodTopPresentation (x i).odd (x i).degree_dvd
  have hsize i := periodTopPresentation_size (x i).odd (x i).degree_dvd
  have embeddings (i : Γ.ι) := @periodTowerRealEmbeddings (F i) _ (real i)
  have exactLaw i := (x i).planeFailure (rk i)
  let law i := (x i).planeLaws (rk i)
  have old : Feas Γ ans g :=
    @periodHigherRankOracleFiltration_feas Γ p n δ cs power K field number prime cycl
      (fun i => (x i).ζ) F real θ A (fun i => (x i).latData) data scale law (fun _ => 0)
      (fun i => (x i).odd) (fun i => (x i).root) pres hsize embeddings (fun i => (x i).latData_enc)
      (fun i => (x i).place) ok space hp hn hδ matrixRoom hCells hx hScale lo hi exactLaw (fun _ => by norm_num)
  have pow i := periodSchedulerCallTheta_pow (ok i)
  have cap i := (x i).quality_le (rk i)
  let adapter := periodTowerForward_feas (D := D) cs power hp.toPoly hN hΘ
    (fun i => (x i).prime) (fun i => (x i).odd) (fun _ => Nat.succ_pos _) (fun i => (x i).degree_dvd)
    pow cap (fun _ => rfl) sizeBound
  have composed : Feas Γ ans' h :=
    old.subst_asked (h := f) (adapter.le (Ctx.Le.query_mono fun i r reached => (fdom i).asks r reached))
      (fun i r reached => periodTowerForward_sure (x i).prime (x i).odd (Nat.succ_pos _) (x i).degree_dvd
        (pow i) (cap i) rfl sizeBound r ((fdom i).asks r reached))
      (fun i r reached => periodTowerForward_event (x i).prime (x i).odd (Nat.succ_pos _) (x i).degree_dvd
        (pow i) (cap i) rfl r ((fdom i).asks r reached))
  obtain ⟨B,bB,events⟩ :=
    @periodHigherRankOracleFiltration_events_bounded Γ p n δ K field number prime cycl
      (fun i => (x i).ζ) F real θ A (fun i => (x i).latData) data scale law (fun _ => 0)
      (fun i => (x i).odd) (fun i => (x i).root) pres hsize embeddings (fun i => (x i).latData_enc)
      (fun i => (x i).place) ok space hp hn hδ matrixRoom hCells hx lo hi exactLaw (fun _ => by norm_num)
  refine ⟨composed.vegas (fun i => ((x i).openHigher_abides (rk i) cs power sizeBound).sure)
    ⟨B,bB,fun i => ((x i).openHigher_events (rk i) cs).trans (events i)⟩,?_⟩
  obtain ⟨N,hN,note⟩ := composed.records
  exact ⟨N,hN,fun i => note i⟩

theorem periodTopHigher_vegas {Γ : Ctx} (cs : ℕ) {x : Γ.ι → PeriodTopInstance}
    (rk : ∀ i, 2 ≤ (x i).input.rank)
    (hp : PolyU Γ fun i => (x i).input.conductor)
    (hn : PolyU Γ fun i => (x i).input.degreePred)
    (hδ : PolyU Γ fun i => (x i).input.rank)
    (hx : Poly Γ fun i => (x i).input.lattice)
    (space : Roomy Γ (fun i => (x i).input.rank) fun i => (periodSchedulerSetting ((x i).ok (rk i))).D)
    (matrixRoom : PBd Γ fun i => (x i).input.conductor ^ ((x i).input.rank*(x i).input.rank)) :
    Vegas Γ (fun i => (QL.gaussian cs).add (periodTowerCorrect (x i).stage))
      (fun i => (x i).openHigher (rk i))
      (fun i => IsFiltrationOver (x i).toPeriodTopFieldInput.basis (x i).input.lattice (x i).lattice) 1 :=
  (periodTopHigher_vegas_notes cs rk hp hn hδ hx space matrixRoom).1

end PrimeFiltration.OneField
