import PrimeFiltration.PeriodDyadicSchedulerHandler
import PrimeFiltration.PeriodTidyImprovementFeas
import PrimeFiltration.PeriodSchedulerReplyGroup
import PrimeFiltration.PeriodSchedulerRootFeas
import QL.P01.Counts.Sizes.Stages

namespace PrimeFiltration.OneField

open QL QL.P01 QL.Shape QL.Approx QL.Boot Matrix Module NumberField

set_option maxHeartbeats 7000000 in
set_option linter.style.haveILetI false in
/-- Feasibility of servicing well-formed scheduler requests, including
the polynomial encoding of each normalized reply. -/
theorem periodDyadicSchedulerHandler_feas {Γ : Ctx} {p n δ : Γ.ι → ℕ} {η : Γ.ι → ℚ}
    (cs power : ℕ) {K : Γ.ι → Type} [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    [∀ i, Fact (p i).Prime] [∀ i, IsCyclotomicExtension {p i} ℚ (K i)]
    {ζ : ∀ i, K i} {F : ∀ i, IntermediateField ℚ (K i)} [∀ i, IsTotallyReal (F i)]
    {θ : ∀ i, Basis (Fin (n i)) ℚ (F i)} {A : ∀ i, Fin (n i) → Finset (ZMod (p i))}
    {U : ∀ i, LatData (F i) (Fin (δ i))} {x : ∀ i, WrittenLattice (n i) (δ i)}
    {planeScale : Γ.ι → ℚ} {laws : ∀ i, Laws (writtenPlaneSig (n i))} {failure : Γ.ι → ℝ}
    (hz : ∀ i, IsPrimitiveRoot (ζ i) (p i)) (pres : ∀ i, IsPeriodPresentation (ζ i) (F i) (θ i) (A i))
    (size : ∀ i a, (A i a).card = finrank (F i) (K i))
    (realField : ∀ i (w : F i →+* ℂ), ∃ v : F i →+* ℝ, w = Complex.ofRealHom.comp v)
    (encoding : ∀ i, IsEncodingOf (θ i) (x i) (U i).lat) (v₀ : ∀ i, Place (F i))
    (ok : ∀ i, ParOk (periodCalibration (p i) (n i), δ i, η i))
    (space : Roomy Γ δ fun i => (periodSchedulerSetting (ok i)).D)
    (hp : PolyU Γ p) (hn : PolyU Γ n) (hδ : PolyU Γ δ) (hη : Poly Γ η)
    (hCells : Poly Γ fun i => writeCells (A i)) (hx : Poly Γ x) (hScale : Poly Γ planeScale)
    (lo : ∀ i, 1 ≤ planeScale i)
    (hi : ∀ i, planeScale i ≤ periodSchedulerCallTheta (p i) (n i) (δ i) (η i))
    (plane : ∀ i t, ∀ μ ∈ laws i
      (writtenImprovementPlaneQuery (periodSchedulerCallTheta (p i) (n i) (δ i) (η i)) t),
      μ.prob {a | ¬WrittenPlaneReply.Correct (θ i) (periodSchedulerCallTheta (p i) (n i) (δ i) (η i))
        (periodSchedulerCallTheta_pow (ok i)) (planeScale i) t a} ≤ failure i)
    (accurate : ∀ i, failure i ≤ 1/32) :
    let P i := periodSchedulerSetting (ok i)
    let N i := periodCalibration (p i) (n i)
    let Θ i := periodSchedulerTheta (p i) (n i) (δ i) (η i)
    let callΘ i := periodSchedulerCallTheta (p i) (n i) (δ i) (η i)
    let T i := periodMultiplicationTable (p i) (fun a => (A i a).image ZMod.val)
    let R i := periodDyadicSchedulerKit (θ i) (U i).lat (p i) (N i) (P i).M (Θ i) (T i) (x i)
    let X i := periodDyadicShapeModel (P i) (periodSchedulerSetting_cQ (ok i)) (hz i)
      (pres i) (size i) (realField i) (U i) (x i) (encoding i) (v₀ i)
    Feas (Γ.query (fun i => (R i).descSig ⊞ (R i).rootSig) (fun i => Sum.elim (X i).DescOk (X i).RootOk))
      (fun u => (baseAns cs).add (writtenPlaneAnswers (n u.1) power)) fun u =>
      periodDyadicSchedulerHandler (θ u.1) (U u.1).lat (p u.1) (N u.1) (P u.1).M (Θ u.1)
        (callΘ u.1) (T u.1) (writeCells (A u.1)) (x u.1) (planeScale u.1) u.2.1 := by
  intro P N Θ callΘ T R X
  have hT : Poly Γ T := (periodMultiplicationTable_poly hp.toPoly (readPeriodCells_poly hn hCells)).congr
    fun i => congrArg (periodMultiplicationTable (p i)) (readPeriodCells_write (A i))
  have hD : PolyU Γ (fun i => (P i).D) :=
    (periodSchedulerSetting_poly (p := p) (n := n) (δ := δ) (η := η) hp hn hδ hη ok space).2.1
  let run (i : Γ.ι) := periodDyadicSchedulerHandler (θ i) (U i).lat (p i) (N i) (P i).M (Θ i)
      (callΘ i) (T i) (writeCells (A i)) (x i) (planeScale i)
  letI coded (i : Γ.ι) : (R i).Coded :=
    periodDyadicShapeKit_coded (p i) (T i) (x i) _ _ _ _
  letI descCode (i : Γ.ι) : InterfaceCode (R i).descSig :=
    ⟨QL.enc, fun _ => inferInstance⟩
  let goodQ (i : Γ.ι) : (R i).descSig.Query ⊕ (R i).rootSig.Query → Prop := Sum.elim (X i).DescOk (X i).RootOk
  refine Feas.query_add (S := fun i => (R i).descSig) (S' := fun i => (R i).rootSig)
    (P := goodQ) (h := run) (ans := fun i => (baseAns cs).add (writtenPlaneAnswers (n i) power)) ?_ ?_
  · let Δ := Γ.query (fun i => (R i).descSig) fun i => (X i).DescOk
    let q (u : Δ.ι) := u.2.1
    have hq : Poly Δ q := Poly.var
    let g (u : Δ.ι) := (q u).1.1
    let j (u : Δ.ι) := (q u).1.2
    let ν (u : Δ.ι) := (2*j u) • ω (δ u.1) (g u)
    let Y i := periodComputedShapeModel (P i) (periodSchedulerSetting_cQ (ok i)) (hz i)
      (pres i) (size i) (realField i) (U i) (x i) (encoding i) (v₀ i)
    have good (u : Δ.ι) : (Y u.1).DescOk (q u) := by
      let e := u.2.2
      exact ⟨e.pos,e.lt,e.four_le,e.le,e.maj,e.pieces,e.pow,e.hyp⟩
    have cols (u : Δ.ι) : 2*j u ≤ (P u.1).D := (good u).le
    have hg (u : Δ.ι) : g u ∈ Set.Ioo 0 (δ u.1) := ⟨(good u).pos,(good u).lt⟩
    have hG : Poly Δ g := hq.sigma_fst.fst
    have hJ : PolyU Δ j := PolyU.of_bd hq.sigma_fst.snd (hD.bd.weaken.of_le fun u => by have := cols u; omega)
    have hzν : Poly Δ ν :=
      ((Poly.const 2).nat_mul hJ.toPoly).shape_smul (Poly.shape_ω hδ.weaken hG)
    have frame : Flags Δ ν := .of_room hzν space.weaken fun u => by
      change ((2*j u) • ω (δ u.1) (g u)).cols ≤ 2 * (periodSchedulerSetting (ok u.1)).D
      rw [cols_smul, cols_ω (hg u).1 (hg u).2.le, mul_one]
      exact (cols u).trans (Nat.le_mul_of_pos_left _ two_pos)
    have raw := periodSchedulerImprovementRaw_feas (Γ := Δ) cs power
      (fun u => hz u.1) (fun u => pres u.1) (fun u => size u.1)
      (fun u => realField u.1) (fun u => encoding u.1) (fun u => v₀ u.1) (fun u => ok u.1)
      space.weaken hp.weaken hn.weaken hδ.weaken hη.weaken hG hJ hCells.weaken hx.weaken
      hq.sigma_snd.fst hq.sigma_snd.snd.fst hq.sigma_snd.snd.snd hScale.weaken
      (fun u => lo u.1) (fun u => hi u.1) (fun u => plane u.1) (fun u => accurate u.1)
      good
    have c := periodTidyImprovementRetry_feas (θ := fun u : Δ.ι => θ u.1) (U := fun u : Δ.ι => (U u.1).lat)
      hn.weaken hδ.weaken hp.toPoly.weaken frame hT.weaken hx.weaken raw
      (fun u => periodSchedulerImprovementRaw_group (ok u.1)
        (hz u.1) (pres u.1) (size u.1) (realField u.1) (U u.1) (x u.1) (encoding u.1) (v₀ u.1)
        (hg u) (q u).2.1 (q u).2.2.1 (q u).2.2.2 (lo u.1) (hi u.1) (laws u.1) (failure u.1)
        (plane u.1) (accurate u.1) _ (good u))
    exact c.congr fun u => by
      classical
      let accepted := Alg.retry ((periodSchedulerImprovementRaw (hg u) (p u.1) (callΘ u.1)
        (writeCells (A u.1)) (x u.1) (planeScale u.1) (q u).2.2.2 (q u).2.1 (q u).2.2.1).bind
          fun a => Alg.step [] (a.bind (periodTidyImprovementReply (θ u.1) (U u.1).lat
            (p u.1) (T u.1) (x u.1) (ν u))))
      change accepted = dite (g u ∈ Set.Ioo 0 (δ u.1)) (fun _ => accepted) (fun _ => pure (.inl (q u).2.1))
      exact (dite_eq_left (t := fun _ => accepted) (e := fun _ => pure (.inl (q u).2.1)) (hg u)).symm
  · let Δ := Γ.query (fun i => (R i).rootSig) fun i => (X i).RootOk
    let q (u : Δ.ι) := u.2.1
    have hq : Poly Δ q := Poly.var
    let ν (u : Δ.ι) := (q u).1
    have limit (u : Δ.ι) : 2*(ν u).cols ≤ (P u.1).D := u.2.2.2.1
    have pol : Poly Δ ν := hq.sigma_fst
    have roomBound : PBd Δ fun u => room (δ u.1) (2*(ν u).cols) :=
      space.weaken.of_le fun u => room_mono _ ((limit u).trans (Nat.le_mul_of_pos_left _ two_pos))
    exact periodSchedulerRoot_retry_feas (Γ := Δ) cs power
      (fun u => hz u.1) (fun u => pres u.1) (fun u => size u.1) (fun u => U u.1)
      (fun u a => (u.2.2.2.2 a).s_pos)
      hp.toPoly.weaken hn.weaken hδ.weaken pol roomBound hCells.weaken hx.weaken hq.sigma_snd

end PrimeFiltration.OneField
