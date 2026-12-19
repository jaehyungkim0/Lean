import SubexponentialFiltration.FullInstanceRun
import PrimeFiltration.SmoothTotientFiltrationForward
import PrimeFiltration.SmoothTotientTowerCorrectSize

namespace SubexponentialFiltration

open QL QL.P01 QL.Approx QL.Boot Matrix Module NumberField PrimeFiltration OneField
open SmoothTotientInstance
open scoped ENNReal

abbrev FullPlaneQuery (i : SmoothTotientInstance) :=
  SmoothPlaneQuery i.origin.conductor (schedulerCap fullPlaneExponent i.origin.conductor) i.degree

abbrev fullPlaneService (i : SmoothTotientInstance) :=
  smoothPlaneCorrect (p := i.origin.conductor) (cap := schedulerCap fullPlaneExponent i.origin.conductor)
    (i.origin.rationalBasis i.stage)

noncomputable def fullInstanceForward (i : SmoothTotientInstance) :
    Alg (SamplingAndCoins ⊞ smoothPlaneSig i.origin.conductor
      (schedulerCap fullPlaneExponent i.origin.conductor) i.degree) (List (List (List ℤ))) :=
  smoothFiltrationForward (fullInstanceParameters i) (i.origin.rationalBasis i.stage)
    (i.origin.multiplication i.stage) (i.origin.integralCoordinates i.stage) i.realInput.2

set_option maxHeartbeats 5200000 in
/-- Resource bounds for the verified scheduler with its plane calls left
open. The size theorem for exact admissible replies applies to the new
calibration without a smoothness premise. -/
theorem fullInstanceForward_resources {Γ : Ctx} {inst : Γ.ι → SmoothTotientInstance} (cs : ℕ)
    (data : Poly Γ fun i => (inst i).input)
    (budget : PBd Γ fun i => smoothFiltrationRoom (fullInstanceParameters (inst i))) :
    (Feas Γ (fun i => (baseAns cs).add (fullPlaneService (inst i))) fun i => fullInstanceForward (inst i)) ∧
    (∀ i, (fullInstanceForward (inst i)).Asks ((baseAns cs).add (fullPlaneService (inst i)))
      (Sum.elim (OnInstance (periodSchedulerSamplingRank (inst i).degree ((inst i).rank+(inst i).rank)
        (setting (fullInstanceParameters (inst i))).D)) (fun _ => True))) ∧
    ∃ E, PBd Γ E ∧ ∀ i,
      (fullInstanceForward (inst i)).events ((QL.gaussian cs).add (fullPlaneService (inst i))).laws ≤ (E i : ℝ≥0∞) := by
  let x := inst
  let : ∀ i, NeZero (x i).origin.conductor := fun _ => inferInstance
  let : ∀ i, Field (x i).origin.Ambient := fun _ => inferInstance
  let : ∀ i, NumberField (x i).origin.Ambient := fun _ => inferInstance
  let : ∀ i, IsCyclotomicExtension {(x i).origin.conductor} ℚ (x i).origin.Ambient := fun _ => inferInstance
  let : ∀ i, IsTotallyReal ((x i).origin.field (x i).stage) := fun _ => inferInstance
  obtain ⟨hp,_,_,hn,hr⟩ := setup_poly data
  obtain ⟨hN,hRows,hX,hG,hD,hT⟩ := blockCoordinates_poly data
  let r := hr.un_add hr
  have cert (i : Γ.ι) := fullInstanceRun_witness (x i) (x i).witness (x i).witness_input
  have comp := smoothRealInput_poly hN hn r hRows hD hT hX hG (fun i => (cert i).1)
  let U i := (cert i).2.1.choose
  have encU i := (cert i).2.1.choose_spec
  let n i := (x i).origin.index (x i).stage
  have hPred : PolyU Γ n := hn.un_sub (Poly.un_const 1) |>.congr fun i =>
    congrArg UnaryNumber.mk (by change n i + 1 - 1 = n i; omega)
  have hC : Poly Γ (fun i => (x i).origin.integralCoordinates (x i).stage) := by
    change Poly Γ (fun i => ((x i).origin.coordinates (x i).stage).map Rat.num)
    exact hD.matrix_map (φ := fun _ => Rat.num) Poly.var.rat_num
  have hc := schedulerCap_poly fullPlaneExponent hp.toPoly
  have bounds i := (x i).degree_le
  have hb i (v : Place ((x i).origin.field (x i).stage))
      (j : Fin ((x i).degree)) : |v ((x i).origin.basis (x i).stage j : (x i).origin.field (x i).stage)| ≤
        ((x i).origin.conductor : ℝ) :=
    ((x i).origin.basis_value (x i).stage j).symm ▸ (x i).origin.basis_short (x i).stage v j
  obtain ⟨power,size⟩ := smoothTowerCorrect_uniform
    (p := fun i => (x i).origin.conductor) (cap := fun i => schedulerCap fullPlaneExponent (x i).origin.conductor)
    (fun i => (x i).origin.basis (x i).stage) hb bounds
  have room : Roomy Γ (fun i => (x i).rank+(x i).rank)
      (fun i => (setting (fullInstanceParameters (x i))).D) :=
    budget.of_le fun _ => (le_max_right _ _).trans (le_max_right _ _)
  have matrices : PBd Γ fun i => (leastCyclotomicSplitPrime (x i).origin.conductor)^
      (((x i).rank+(x i).rank)*((x i).rank+(x i).rank)) :=
    budget.of_le fun _ => (le_max_left _ _).trans (le_max_right _ _)
  obtain ⟨feas,ok,events⟩ :=
    smoothFiltrationForward_resources (Γ := Γ) cs power (fun i => (x i).origin.primitive)
      (fun i => (x i).origin.basis (x i).stage) (fun i => (x i).origin.integralCoordinates_spec (x i).stage)
      hb bounds (fun i => (x i).origin.basis_product (x i).stage) (U := U) encU
      (fun _ => Classical.choice inferInstance) (fun i => fullInstanceParameters (x i))
      room hc hp hPred r (fun i => (x i).origin.large.le) matrices hC hN hT comp.snd size
  exact ⟨feas,fun i => (ok i).asks.mono (by rintro (q|q) h; exacts [h,trivial]),events⟩

end SubexponentialFiltration
