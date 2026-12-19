import PrimeFiltration.PeriodDyadicSchedulerCycles
import PrimeFiltration.PeriodDyadicSchedulerHandlerFeas
import PrimeFiltration.PeriodSchedulerInitializationCost
import PrimeFiltration.PeriodSchedulerSlackBound
import PrimeFiltration.ReachedQueryFeas

namespace PrimeFiltration.OneField

open QL QL.P01 QL.Shape QL.Approx QL.Boot Matrix Module NumberField

set_option maxHeartbeats 6500000 in
/-- The initialized scheduler is feasible in the bounded-answer oracle
model under the stated room condition. -/
theorem periodDyadicSchedulerCycles_feas {Γ : Ctx} {p n δ : Γ.ι → ℕ} {η : Γ.ι → ℚ}
    (cs power : ℕ) {K : Γ.ι → Type} [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    [∀ i, Fact (p i).Prime] [∀ i, IsCyclotomicExtension {p i} ℚ (K i)]
    {ζ : ∀ i, K i} {F : ∀ i, IntermediateField ℚ (K i)} [∀ i, IsTotallyReal (F i)]
    {θ : ∀ i, Basis (Fin (n i+1)) ℚ (F i)} {A : ∀ i, Fin (n i+1) → Finset (ZMod (p i))}
    {U : ∀ i, LatData (F i) (Fin (δ i))} {x : ∀ i, WrittenLattice (n i+1) (δ i)}
    {planeScale : Γ.ι → ℚ} {laws : ∀ i, Laws (writtenPlaneSig (n i+1))} {failure : Γ.ι → ℝ}
    (hz : ∀ i, IsPrimitiveRoot (ζ i) (p i)) (pres : ∀ i, IsPeriodPresentation (ζ i) (F i) (θ i) (A i))
    (size : ∀ i a, (A i a).card = finrank (F i) (K i))
    (realField : ∀ i (w : F i →+* ℂ), ∃ v : F i →+* ℝ, w = Complex.ofRealHom.comp v)
    (enc : ∀ i, IsEncodingOf (θ i) (x i) (U i).lat) (v₀ : ∀ i, Place (F i))
    (ok : ∀ i, ParOk (periodCalibration (p i) (n i+1), δ i, η i))
    (space : Roomy Γ δ fun i => (periodSchedulerSetting (ok i)).D)
    (hp : PolyU Γ p) (hn : PolyU Γ n) (hδ : PolyU Γ δ) (hη : Poly Γ η)
    (hCells : Poly Γ fun i => writeCells (A i)) (hx : Poly Γ x) (hScale : Poly Γ planeScale)
    (lo : ∀ i, 1 ≤ planeScale i)
    (hi : ∀ i, planeScale i ≤ periodSchedulerCallTheta (p i) (n i+1) (δ i) (η i))
    (plane : ∀ i t, ∀ μ ∈ laws i
      (writtenImprovementPlaneQuery (periodSchedulerCallTheta (p i) (n i+1) (δ i) (η i)) t),
      μ.prob {a | ¬WrittenPlaneReply.Correct (θ i) (periodSchedulerCallTheta (p i) (n i+1) (δ i) (η i))
        (periodSchedulerCallTheta_pow (ok i)) (planeScale i) t a} ≤ failure i)
    (accurate : ∀ i, failure i ≤ 1/32) :
    Feas Γ (fun i => (baseAns cs).add (writtenPlaneAnswers (n i+1) power)) fun i =>
      periodDyadicSchedulerCycles (ok i) (U i) (x i) (enc i) (A i) (planeScale i) := by
  let P i := periodSchedulerSetting (ok i)
  let N i := periodCalibration (p i) (n i+1)
  let Θ i := periodSchedulerTheta (p i) (n i+1) (δ i) (η i)
  let callΘ i := periodSchedulerCallTheta (p i) (n i+1) (δ i) (η i)
  let T i := periodMultiplicationTable (p i) (fun a => (A i a).image ZMod.val)
  let V i : Matrix (Fin (n i+1)) (Fin (n i+1)) ℚ := .of (periodSharpRows (p i) (n i+1) (writeCells (A i)))
  let R i := periodDyadicSchedulerKit (θ i) (U i).lat (p i) (N i) (P i).M (Θ i) (T i) (x i)
  let X i := periodDyadicShapeModel (P i) (periodSchedulerSetting_cQ (ok i)) (hz i) (pres i)
    (size i) (realField i) (U i) (x i) (enc i) (v₀ i)
  let trim i := PeriodSchedulerTrim (p i) (T i) (x i)
  let C i : (R i).Tab (P i).D := periodInitialTable (T i) (x i)
  let W i : List (R i).Sub := [writtenSaturatedZero (θ i) (U i).lat,
    writtenSaturatedWhole (θ i) (x i) (U i).lat (enc i)]
  let a i := periodInitialSlack (T i) (x i)
  let ans i := (baseAns cs).add (writtenPlaneAnswers (n i+1) power)
  let run i := periodDyadicSchedulerHandler (θ i) (U i).lat (p i) (N i) (P i).M (Θ i)
    (callΘ i) (T i) (writeCells (A i)) (x i) (planeScale i)
  let det i := ((periodDeterminantCalls (p i) (P i).D (T i) (V i) (x i)).retry.inl :
    Alg (WrittenImprovementSig (n i+1)) (List ((Fin (n i+1) → ℚ) × ℚ)))
  have hn' := hn.un_add (Poly.un_const 1)
  have hT : Poly Γ T := (periodMultiplicationTable_poly hp.toPoly (readPeriodCells_poly hn' hCells)).congr
    fun i => congrArg (periodMultiplicationTable (p i)) (readPeriodCells_write (A i))
  have hD : PolyU Γ fun i => (P i).D :=
    (periodSchedulerSetting_poly (p := p) (n := fun i => n i + 1) (δ := δ) (η := η)
      hp hn' hδ hη ok space).2.1
  have hC : Poly Γ C := periodInitialTable_poly hn' hδ hD space hT hx
  have hW : Poly Γ W := periodInitialChain_poly enc hn' hδ hx
  have ha : Poly Γ a := periodInitialSlack_poly hn' hδ hT hx
  have haB : PBdR Γ (fun i => (a i : ℝ)) := periodInitialSlack_bounded hn' hδ hT hx
  obtain ⟨y, _, fast⟩ := periodDyadicModel_exists_fast hn' hδ hp hx hη ha haB hCells
    hz pres size realField enc v₀ ok space
  have hd : Feas Γ ans det := periodDeterminantCalls_feas cs power hz pres size realField v₀ enc
    (fun i => two_pos.trans_le (ok i).two_le) hp hn hδ hD hx hCells
  let Δ := Γ.ext (fun i => List ((Fin (n i+1) → ℚ) × ℚ)) fun i => (det i).Out (ans i)
  let O (u : Δ.ι) : (R u.1).Tab (P u.1).D := periodDeterminantTable (T u.1) (x u.1) u.2.1
  have hO : Poly Δ O := periodDeterminantTable_poly hn'.weaken hδ.weaken hD.weaken space.weaken
    hT.weaken hx.weaken Poly.var
  have I (u : Δ.ι) : (X u.1).Inv (O u) (C u.1) (W u.1) (a u.1) := by
    let i := u.1
    have valid := (periodDeterminantCalls_spec (P i) (periodSchedulerSetting_cQ (ok i)) (hz i) (pres i)
      (size i) (realField i) (U i) (x i) (enc i) (v₀ i) (fun q => ans i (.inl q))).1
    have sure := valid.sure _ (Alg.out_retry.1 (Alg.out_inl.1 u.2.2)) u.2.1 rfl
    obtain ⟨inv,_⟩ := periodInitialTable_inv (P i) (periodSchedulerSetting_cQ (ok i)) (hz i) (pres i)
      (size i) (realField i) (U i) (x i) (enc i) (v₀ i)
      (periodInitialSlack_near (hz i) (pres i) (size i) (U i) (x i) (enc i)) (O u) sure
    exact ⟨⟨inv.ones,inv.family,inv.bot,inv.top,inv.le,inv.slack⟩,inv.term,inv.increasing⟩
  let body (u : Δ.ι) := cycles (R := R u.1) (D := (P u.1).D) (P u.1).M (η u.1) (O u) (C u.1) (W u.1) (a u.1)
  let tidy (u : Δ.ι) := (X u.1).tidy (trim u.1)
  have hb : Feas Δ tidy body := Feas.cycles Const.boot_good
    (fast.le Ctx.Le.refl.ext) hO hC.weaken hW.weaken ha.weaken I
  have asks (u : Δ.ι) q (reached : (body u).Asked (tidy u) q) :
      Sum.elim (X u.1).DescOk (X u.1).RootOk q := by
    have hq := (I u).cycles_asks Const.boot_good q (reached.mono ((X u.1).tidy_le (trim u.1)))
    cases q
    · exact hq.ok
    · exact hq
  have handler := periodDyadicSchedulerHandler_feas (Γ := Δ)
    (p := fun u => p u.1) (n := fun u => n u.1 + 1) (δ := fun u => δ u.1)
    (η := fun u => η u.1) (planeScale := fun u => planeScale u.1)
    (laws := fun u => laws u.1) (failure := fun u => failure u.1) cs power
    (fun u => hz u.1) (fun u => pres u.1) (fun u => size u.1) (fun u => realField u.1)
    (fun u => enc u.1) (fun u => v₀ u.1) (fun u => ok u.1)
    space.weaken hp.weaken hn'.weaken hδ.weaken hη.weaken hCells.weaken hx.weaken hScale.weaken
    (fun u => lo u.1) (fun u => hi u.1) (fun u => plane u.1) (fun u => accurate u.1)
  have sure (u : Δ.ι) q (reached : (body u).Asked (tidy u) q) :
      (run u.1 q).Sure (ans u.1) (tidy u q) := by
    let i := u.1
    exact (periodDyadicSchedulerHandler_abides (ok i) (hz i) (pres i) (size i) (realField i)
      (U i) (x i) (enc i) (v₀ i) (lo i) (hi i) (laws i) (failure i) (plane i) (accurate i)
      (ans i) q (asks u q reached)).sure
  have event (u : Δ.ι) q (reached : (body u).Asked (tidy u) q) :
      (run u.1 q).Event := by
    have valid := asks u q reached
    cases q with
    | inl q =>
      have hg : q.1.1 ∈ Set.Ioo 0 (δ u.1) := ⟨valid.pos,valid.lt⟩
      classical
      let i := u.1
      let accepted := Alg.retry ((periodSchedulerImprovementRaw hg (p i) (callΘ i)
        (writeCells (A i)) (x i) (planeScale i) q.2.2.2 q.2.1 q.2.2.1).bind
          fun b => Alg.step [] (b.bind (periodTidyImprovementReply (θ i) (U i).lat
            (p i) (T i) (x i) ((2*q.1.2) • ω (δ i) q.1.1))))
      change (dite (q.1.1 ∈ Set.Ioo 0 (δ i)) (fun _ => accepted) (fun _ => pure (.inl q.2.1))).Event
      exact (dite_eq_left (t := fun _ => accepted) (e := fun _ => pure (.inl q.2.1)) hg).symm ▸
        (by trivial : accepted.Event)
    | inr q =>
      exact Alg.Event.inl (by trivial : (Alg.retry (periodSchedulerRoot (p u.1)
        (writeCells (A u.1)) (x u.1) q.1 q.2)).Event)
  let S (u : Δ.ι) : Interface := (R u.1).descSig ⊞ (R u.1).rootSig
  let valid (u : Δ.ι) : (S u).Query → Prop := Sum.elim (X u.1).DescOk (X u.1).RootOk
  let reached (u : Δ.ι) (q : (S u).Query) := (body u).Asked (tidy u) q
  let Requests := Δ.query S reached
  let Valid := Δ.query S valid
  have hle : Ctx.Le Requests Valid (fun v => ⟨v.1, ⟨v.2.1, asks v.1 v.2.1 v.2.2⟩⟩) :=
    Ctx.Le.query_mono (Γ := Δ) (S := S) (ok := reached) (ok' := valid) asks
  have service : Feas Valid (fun v => ans v.1.1) (fun v => run v.1.1 v.2.1) := handler
  have served : Feas Requests (fun v => ans v.1.1) (fun v => run v.1.1 v.2.1) := service.le hle
  have replaced : Feas Δ (fun u => ans u.1) fun u => (body u).subst (run u.1) :=
    Feas.subst_asked (Γ := Δ) (S := S) (S' := fun u => WrittenImprovementSig (n u.1+1))
      (h := fun u => run u.1) hb served sure event
  let Init (u : Δ.ι) := (R u.1).Tab (P u.1).D × (R u.1).Tab (P u.1).D × List (R u.1).Sub × ℚ
  let seed (u : Δ.ι) : Init u := (O u,C u.1,W u.1,a u.1)
  have setup : Poly Δ seed := hO.mk (hC.weaken.mk (hW.weaken.mk ha.weaken))
  let init (u : Δ.ι) : Alg (WrittenImprovementSig (n u.1+1)) (Init u) := Alg.step [] (seed u)
  let E := Δ.ext Init fun u => (init u).Out (ans u.1)
  let endRun (u : Δ.ι) (start : Init u) :=
    ((cycles (R := R u.1) (D := (P u.1).D) (P u.1).M (η u.1)
      start.1 start.2.1 start.2.2.1 start.2.2.2).subst (run u.1)).bind fun r => pure (start.1,r)
  have replay : Feas E (fun v => ans v.1.1) fun v => (body v.1).subst (run v.1.1) := replaced.weaken
  have paid : Feas E (fun v => ans v.1.1) fun v => endRun v.1 (seed v.1) := by
    exact replay.bind (Feas.pure (hO.weaken.weaken.mk Poly.var))
  have close : Feas E (fun v => ans v.1.1) fun v => endRun v.1 v.2.1 :=
    paid.congr fun v => congrArg (endRun v.1) ((Alg.out_step.1 v.2.2).symm)
  have start : Feas Δ (fun u => ans u.1) init := Feas.step [] setup
  exact hd.bind (start.bind close)

end PrimeFiltration.OneField
