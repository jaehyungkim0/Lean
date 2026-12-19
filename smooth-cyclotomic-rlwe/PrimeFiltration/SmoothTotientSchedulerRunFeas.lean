import PrimeFiltration.SmoothTotientSchedulerHandlerFeas
import PrimeFiltration.SmoothTotientSchedulerInitializationCost
import PrimeFiltration.SmoothTotientSchedulerModelFast
import PrimeFiltration.SmoothTotientDeterminantCallsCost
import PrimeFiltration.PeriodSchedulerSlackBound
import PrimeFiltration.ReachedQueryFeas

namespace PrimeFiltration

open QL QL.P01 QL.Shape QL.Approx QL.Boot Matrix Module NumberField OneField

set_option maxHeartbeats 7000000 in
/-- Feasibility of the initialized scheduler over written field tables. -/
theorem smoothSchedulerRun_feas {Γ : Ctx} {cap p n δ : Γ.ι → ℕ} [∀ i, NeZero (p i)] {η : Γ.ι → ℚ}
    (cs power : ℕ) {K : Γ.ι → Type} [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    [∀ i, IsCyclotomicExtension {p i} ℚ (K i)]
    {ζ : ∀ i, K i} {F : ∀ i, IntermediateField ℚ (K i)} [∀ i, IsTotallyReal (F i)]
    {θ : ∀ i, Basis (Fin (n i+1)) ℚ (F i)}
    {U : ∀ i, LatData (F i) (Fin (δ i))} {x : ∀ i, WrittenLattice (n i+1) (δ i)}
    {planeScale : Γ.ι → ℚ} {laws : ∀ i, Laws (writtenPlaneSig (n i+1))} {failure : Γ.ι → ℝ}
    (hz : ∀ i, IsPrimitiveRoot (ζ i) (p i))
    (B₀ : ∀ i, Basis (Fin (n i+1)) ℤ (𝓞 (F i))) (hB₀ : ∀ i j, (B₀ i j : F i) = θ i j)
    {D₀ : ∀ i, Matrix (Fin ((hz i).powerBasis ℚ).dim) (Fin (n i+1)) ℚ}
    (cols : ∀ i j, (D₀ i).col j = ((hz i).powerBasis ℚ).basis.equivFun ((B₀ i j : F i) : K i))
    (short : ∀ i (v : Place (F i)) j, |v (θ i j)| ≤ (p i : ℝ)) (degree : ∀ i, n i+1 ≤ p i)
    {T : ∀ i, Fin (n i+1) → Fin (n i+1) → Fin (n i+1) → ℚ} {one : ∀ i, Fin (n i+1) → ℚ}
    (hT : ∀ i, IsMultiplicationTable (θ i) (T i))
    (hOne : ∀ i, (θ i).equivFun.symm (one i) = 1)
    (enc : ∀ i, IsEncodingOf (θ i) (x i) (U i).lat) (v₀ : ∀ i, Place (F i))
    (ok : ∀ i, ParOk (primePowerCalibration (cap i) (p i) (n i+1), δ i, η i))
    (space : Roomy Γ δ fun i => (setting (ok i)).D)
    (hc : PolyU Γ cap) (hp : PolyU Γ p) (hn : PolyU Γ n) (hδ : PolyU Γ δ) (hη : Poly Γ η)
    (hD₀ : Poly Γ D₀) (hDim : PolyU Γ fun i => ((hz i).powerBasis ℚ).dim)
    (hTable : Poly Γ T) (ho : Poly Γ one) (hx : Poly Γ x)
    (hScale : Poly Γ planeScale)
    (lo : ∀ i, 1 ≤ planeScale i)
    (hi : ∀ i, planeScale i ≤ primePowerCallTheta (cap i) (p i) (n i+1) (δ i) (η i))
    (plane : ∀ i t, ∀ μ ∈ laws i
      (writtenImprovementPlaneQuery (primePowerCallTheta (cap i) (p i) (n i+1) (δ i) (η i)) t),
      μ.prob {a | ¬WrittenPlaneReply.Correct (θ i) (primePowerCallTheta (cap i) (p i) (n i+1) (δ i) (η i))
        (primePowerCallTheta_pow (ok i)) (planeScale i) t a} ≤ failure i)
    (accurate : ∀ i, failure i ≤ 1/32) :
    Feas Γ (fun i => (baseAns cs).add (writtenPlaneAnswers (n i+1) power)) fun i =>
      smoothSchedulerRun (ok i) (U i) (x i) (enc i) (D₀ i) (T i) (one i) (planeScale i) := by
  let P i := setting (ok i)
  let N i := primePowerCalibration (cap i) (p i) (n i+1)
  let Θ i := thetaOf (N i) (δ i) (P i).D
  let callΘ i := primePowerCallTheta (cap i) (p i) (n i+1) (δ i) (η i)
  let row (i : Γ.ι) (v : Place (F i)) : ∑ j, |v (θ i j)| ≤ (((n i+1)*p i : ℕ) : ℝ) :=
    (Finset.sum_le_sum (fun j _ => short i v j)).trans_eq (by simp [Nat.cast_mul])
  let R i := smoothSchedulerKit (θ i) (U i).lat ((n i+1)*p i) (N i) (P i).M (Θ i) (T i) (one i) (x i)
  let X i := smoothSchedulerComparisonModel (p := p i) (P i) rfl (row i) (B₀ i) (hB₀ i)
    (hT i) (one i) (hOne i) (U i) (x i) (enc i) (v₀ i)
  let trim i := TableSchedulerTrim ((n i+1)*p i) (T i) (one i) (x i)
  let C i : (R i).Tab (P i).D := tableInitialTable (T i) (one i) (x i)
  let W i : List (R i).Sub := [writtenSaturatedZero (θ i) (U i).lat,
    writtenSaturatedWhole (θ i) (x i) (U i).lat (enc i)]
  let a i := periodInitialSlack (T i) (x i)
  let ans i := (baseAns cs).add (writtenPlaneAnswers (n i+1) power)
  let run i := smoothSchedulerHandler (θ := θ i) (ok i) (U i) (x i) (D₀ i) (T i) (one i) (planeScale i)
  let det i := ((smoothDeterminantCalls (p i) (P i).D (T i) (one i) (x i)).retry.inl :
    Alg (WrittenImprovementSig (n i+1)) (List ((Fin (n i+1) → ℚ) × ℚ)))
  have hn' := hn.un_succ
  have hN := primePowerCalibration_poly hc hp.toPoly hn'
  have hD := (smoothSchedulerSetting_poly hN hδ hη ok space).2.1
  have hC : Poly Γ C := tableInitialTable_poly hn' hδ hD space hTable ho hx
  have hW : Poly Γ W := periodInitialChain_poly enc hn' hδ hx
  have ha : Poly Γ a := periodInitialSlack_poly hn' hδ hTable hx
  have haB : PBdR Γ (fun i => (a i : ℝ)) := periodInitialSlack_bounded hn' hδ hTable hx
  obtain ⟨y, _, fast⟩ := smoothSchedulerModel_exists_fast hn hδ hp.toPoly hN hx hη ha haB
    hTable ho hT hOne B₀ hB₀ row enc v₀ ok space
  have hd : Feas Γ ans det := smoothDeterminantCalls_feas cs power hz B₀ hB₀ short hT one hOne v₀ enc
    (fun i => two_pos.trans_le (ok i).two_le) hp hn hδ hD hx hTable ho
  let Δ := Γ.ext (fun i => List ((Fin (n i+1) → ℚ) × ℚ)) fun i => (det i).Out (ans i)
  let O (u : Δ.ι) : (R u.1).Tab (P u.1).D := smoothDeterminantTable (T u.1) (one u.1) (x u.1) u.2.1
  have hO : Poly Δ O := smoothDeterminantTable_poly hn'.weaken hδ.weaken hD.weaken space.weaken
    hTable.weaken ho.weaken hx.weaken Poly.var
  have I (u : Δ.ι) : (X u.1).Inv (O u) (C u.1) (W u.1) (a u.1) := by
    let i := u.1
    have valid := (smoothDeterminantCalls_spec (P i) rfl (hz i) (B₀ i) (hB₀ i)
      (short i) (degree i) (hT i) (one i) (hOne i) (U i) (x i) (enc i) (v₀ i) (fun q => ans i (.inl q))).1
    have sure := valid.sure _ (Alg.out_retry.1 (Alg.out_inl.1 u.2.2)) u.2.1 rfl
    obtain ⟨inv,_⟩ := tableInitialTable_inv (P i) rfl (row i) (B₀ i) (hB₀ i)
      (hT i) (one i) (hOne i) (U i) (x i) (enc i) (v₀ i)
      (primePowerInitialSlack_near (hT i) (B₀ i) (hB₀ i) (U i) (x i) (enc i)) (O u) sure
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
  have handler := smoothSchedulerHandler_feas (Γ := Δ) cs power
    (fun u => hz u.1) (fun u => B₀ u.1) (fun u => hB₀ u.1) (fun u => cols u.1)
    (fun u => short u.1) (fun u => degree u.1) (fun u => hT u.1) (fun u => hOne u.1)
    (fun u => enc u.1) (fun u => v₀ u.1) (fun u => ok u.1)
    space.weaken hc.weaken hp.weaken hn.weaken hδ.weaken hη.weaken hD₀.weaken hDim.weaken
    hTable.weaken ho.weaken hx.weaken hScale.weaken (fun u => lo u.1) (fun u => hi u.1)
    (fun u => plane u.1) (fun u => accurate u.1)
  have sure (u : Δ.ι) q (reached : (body u).Asked (tidy u) q) :
      (run u.1 q).Sure (ans u.1) (tidy u q) := by
    let i := u.1
    exact smoothSchedulerHandler_sure (ok i) (hz i) (B₀ i) (hB₀ i) (short i) (degree i) (D₀ i) (cols i)
      (hT i) (one i) (hOne i) (U i) (x i) (enc i) (v₀ i) (lo i) (hi i)
      (laws i) (failure i) (plane i) (accurate i) (ans i) q (asks u q reached)
  have event (u : Δ.ι) q (reached : (body u).Asked (tidy u) q) :
      (run u.1 q).Event := by
    have valid := asks u q reached
    cases q with
    | inl q =>
      have hg : q.1.1 ∈ Set.Ioo 0 (δ u.1) := ⟨valid.pos,valid.lt⟩
      classical
      let i := u.1
      let accepted := Alg.retry ((smoothSchedulerImprovementRaw hg (p i) (callΘ i)
        (D₀ i) (T i) (one i) (x i) (planeScale i) q.2.2.2 q.2.1 q.2.2.1).bind
          fun b => Alg.step [] (b.bind (smoothTidyImprovementReply (θ i) (U i).lat
            ((n i+1)*p i) (T i) (one i) (x i) ((2*q.1.2) • ω (δ i) q.1.1))))
      change (dite (q.1.1 ∈ Set.Ioo 0 (δ i)) (fun _ => accepted) (fun _ => pure (.inl q.2.1))).Event
      exact (dite_eq_left (t := fun _ => accepted) (e := fun _ => pure (.inl q.2.1)) hg).symm ▸
        (by trivial : accepted.Event)
    | inr q =>
      exact Alg.Event.inl (by trivial : (Alg.retry (smoothSchedulerRoot (p u.1)
        (T u.1) (one u.1) (x u.1) q.1 q.2)).Event)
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
  refine hd.bind (start.bind (close.congr ?_))
  intro v
  rcases v.2.1 with ⟨O, C, W, a⟩
  dsimp only [endRun,run]
  unfold smoothSchedulerHandler P
  congr 2
  funext q
  cases q <;> rfl

end PrimeFiltration
