import PrimeFiltration.SmoothTotientSchedulerRun
import PrimeFiltration.SmoothTotientSchedulerImprovementFeas
import PrimeFiltration.SmoothTotientSchedulerReplyGroup
import PrimeFiltration.SmoothTotientTidyImprovementFeas
import PrimeFiltration.SmoothTotientSchedulerRootFeas

namespace PrimeFiltration

open QL QL.P01 QL.Shape QL.Square QL.Approx QL.Boot Matrix Module NumberField OneField

noncomputable def smoothSchedulerHandler
    {p cap n δ N : ℕ} [NeZero p] {K : Type} [Field K] [NumberField K] {F : IntermediateField ℚ K}
    [IsTotallyReal F] {θ : Basis (Fin (n+1)) ℚ F} {η : ℚ}
    [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]
    (h : ParOk (primePowerCalibration cap p (n+1), δ, η))
    (U : LatData F (Fin δ)) (x : WrittenLattice (n+1) δ)
    (D : Matrix (Fin N) (Fin (n+1)) ℚ)
    (T : Fin (n+1) → Fin (n+1) → Fin (n+1) → ℚ) (one : Fin (n+1) → ℚ) (planeScale : ℚ) :
    let R := smoothSchedulerKit θ U.lat ((n+1)*p) (primePowerCalibration cap p (n+1))
      (setting h).M (thetaOf (primePowerCalibration cap p (n+1)) δ (setting h).D) T one x
    (q : (R.descSig ⊞ R.rootSig).Query) →
      Alg (WrittenImprovementSig (n+1)) ((R.descSig ⊞ R.rootSig).Answer q) :=
  fun q => match q with
    | .inl a => smoothSchedulerDesc h U x D T one planeScale a
    | .inr a => (smoothSchedulerRoot p T one x a.1 a.2).retry.inl

set_option maxHeartbeats 7000000 in
set_option linter.style.haveILetI false in
theorem smoothSchedulerHandler_feas {Γ : Ctx} {cap p n δ : Γ.ι → ℕ} [∀ i, NeZero (p i)] {η : Γ.ι → ℚ}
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
    let P i := setting (ok i)
    let N i := primePowerCalibration (cap i) (p i) (n i+1)
    let Θ i := thetaOf (N i) (δ i) (P i).D
    let R i := smoothSchedulerKit (θ i) (U i).lat ((n i+1)*p i) (N i) (P i).M (Θ i) (T i) (one i) (x i)
    let row (i) (v : Place (F i)) : ∑ j, |v (θ i j)| ≤ (((n i+1)*p i : ℕ) : ℝ) :=
      (Finset.sum_le_sum (fun j _ => short i v j)).trans_eq (by simp [Nat.cast_mul])
    let X i := smoothSchedulerComparisonModel (p := p i) (P i) rfl (row i)
      (B₀ i) (hB₀ i) (hT i) (one i) (hOne i) (U i) (x i) (enc i) (v₀ i)
    Feas (Γ.query (fun i => (R i).descSig ⊞ (R i).rootSig) (fun i => Sum.elim (X i).DescOk (X i).RootOk))
      (fun u => (baseAns cs).add (writtenPlaneAnswers (n u.1+1) power)) fun u =>
      smoothSchedulerHandler (θ := θ u.1) (ok u.1) (U u.1) (x u.1) (D₀ u.1)
        (T u.1) (one u.1) (planeScale u.1) u.2.1 := by
  intro P N Θ R row X
  let Q i := primePowerCallTheta (cap i) (p i) (n i+1) (δ i) (η i)
  let run i := smoothSchedulerHandler (θ := θ i) (ok i) (U i) (x i) (D₀ i) (T i) (one i) (planeScale i)
  have hn' := hn.un_succ
  have hD := (smoothSchedulerSetting_poly (primePowerCalibration_poly hc hp.toPoly hn') hδ hη ok space).2.1
  letI coded (i : Γ.ι) : (R i).Coded :=
    tableShapeKit_coded ((n i+1)*p i) (T i) (one i) (x i) _ _ _ _
  letI descCode (i : Γ.ι) : InterfaceCode (R i).descSig :=
    ⟨QL.enc, fun _ => inferInstance⟩
  let goodQ (i : Γ.ι) : (R i).descSig.Query ⊕ (R i).rootSig.Query → Prop := Sum.elim (X i).DescOk (X i).RootOk
  refine Feas.query_add (S := fun i => (R i).descSig) (S' := fun i => (R i).rootSig)
    (P := goodQ) (h := run) (ans := fun i => (baseAns cs).add (writtenPlaneAnswers (n i+1) power)) ?_ ?_
  · let Δ := Γ.query (fun i => (R i).descSig) fun i => (X i).DescOk
    let q (u : Δ.ι) := u.2.1
    have hq : Poly Δ q := Poly.var
    let g (u : Δ.ι) := (q u).1.1
    let j (u : Δ.ι) := (q u).1.2
    let ν (u : Δ.ι) := (2*j u) • ω (δ u.1) (g u)
    let Y i := tableComputedShapeModel (P i) (m₁ := (n i+1)*p i) rfl (row i)
      (B₀ i) (hB₀ i) (hT i) (one i) (hOne i) (U i) (x i) (enc i) (v₀ i)
    have good (u : Δ.ι) : (Y u.1).DescOk (q u) := by
      let e := u.2.2
      exact ⟨e.pos,e.lt,e.four_le,e.le,e.maj,e.pieces,e.pow,e.hyp⟩
    have colBound (u : Δ.ι) : 2*j u ≤ (P u.1).D := (good u).le
    have hg (u : Δ.ι) : g u ∈ Set.Ioo 0 (δ u.1) := ⟨(good u).pos,(good u).lt⟩
    have hG : Poly Δ g := hq.sigma_fst.fst
    have hJ : PolyU Δ j := PolyU.of_bd hq.sigma_fst.snd (hD.bd.weaken.of_le fun u => by
      change j u ≤ (P u.1).D
      have h := colBound u
      omega)
    have hzν : Poly Δ ν :=
      ((QL.Poly.const 2).nat_mul hJ.toPoly).shape_smul (Poly.shape_ω hδ.weaken hG)
    have frame : Flags Δ ν := .of_room hzν space.weaken fun u => by
      change ((2*j u) • ω (δ u.1) (g u)).cols ≤ 2 * (setting (ok u.1)).D
      rw [cols_smul, cols_ω (hg u).1 (hg u).2.le, mul_one]
      exact (colBound u).trans (Nat.le_mul_of_pos_left _ two_pos)
    have raw := smoothSchedulerImprovementRaw_feas (Γ := Δ) cs power
      (fun u => hz u.1) (fun u => B₀ u.1) (fun u => hB₀ u.1) (fun u => cols u.1)
      (fun u => short u.1) (fun u => degree u.1) (fun u => hT u.1) (fun u => hOne u.1)
      (fun u => enc u.1) (fun u => v₀ u.1) (fun u => ok u.1)
      space.weaken hc.weaken hp.weaken hn.weaken hδ.weaken hη.weaken hG hJ
      hD₀.weaken hDim.weaken hTable.weaken ho.weaken hx.weaken
      hq.sigma_snd.fst hq.sigma_snd.snd.fst hq.sigma_snd.snd.snd hScale.weaken
      (fun u => lo u.1) (fun u => hi u.1) (fun u => plane u.1) (fun u => accurate u.1)
      good
    have c := smoothTidyImprovementRetry_feas (θ := fun u : Δ.ι => θ u.1) (U := fun u : Δ.ι => (U u.1).lat)
      hn'.weaken hδ.weaken (hn'.toPoly.nat_mul hp.toPoly).weaken frame hTable.weaken ho.weaken hx.weaken raw
      (fun u => smoothSchedulerImprovementRaw_group (ok u.1)
        (hz u.1) (B₀ u.1) (hB₀ u.1) (short u.1) (degree u.1) (D₀ u.1) (cols u.1)
        (hT u.1) (one u.1) (hOne u.1) (U u.1) (x u.1) (enc u.1) (v₀ u.1)
        (hg u) (q u).2.1 (q u).2.2.1 (q u).2.2.2 (lo u.1) (hi u.1) (laws u.1) (failure u.1)
        (plane u.1) (accurate u.1) _ (good u))
    exact c.congr fun u => by
      classical
      let accepted := Alg.retry ((smoothSchedulerImprovementRaw (hg u) (p u.1) (Q u.1)
        (D₀ u.1) (T u.1) (one u.1) (x u.1) (planeScale u.1) (q u).2.2.2 (q u).2.1 (q u).2.2.1).bind
          fun a => Alg.step [] (a.bind (smoothTidyImprovementReply (θ u.1) (U u.1).lat
            ((n u.1+1)*p u.1) (T u.1) (one u.1) (x u.1) (ν u))))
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
    exact smoothSchedulerRoot_retry_feas (Γ := Δ) cs power
      (fun u => hT u.1) (fun u => hOne u.1) (fun u => U u.1)
      (fun u a => (u.2.2.2.2 a).s_pos)
      hp.toPoly.weaken (fun _ => NeZero.pos _) hn'.weaken hδ.weaken pol roomBound hTable.weaken ho.weaken hx.weaken hq.sigma_snd

section
variable {p cap n δ : ℕ} [NeZero p] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin (n+1)) ℚ F} [IsTotallyReal F]
    {T : Fin (n+1) → Fin (n+1) → Fin (n+1) → ℚ}
    [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]

set_option maxHeartbeats 5900000 in
theorem smoothSchedulerHandler_sure
    {η : ℚ} (h : ParOk (primePowerCalibration cap p (n+1), δ, η))
    (hz : IsPrimitiveRoot ζ p)
    (B : Basis (Fin (n+1)) ℤ (𝓞 F)) (hB : ∀ i, (B i : F) = θ i)
    (short : ∀ (v : Place F) j, |v (θ j)| ≤ (p : ℝ)) (degree : n+1 ≤ p)
    (D₀ : Matrix (Fin (hz.powerBasis ℚ).dim) (Fin (n+1)) ℚ)
    (cols : ∀ i, D₀.col i = (hz.powerBasis ℚ).basis.equivFun ((B i : F) : K))
    (hT : IsMultiplicationTable θ T) (one : Fin (n+1) → ℚ) (hOne : θ.equivFun.symm one = 1)
    (U : LatData F (Fin δ)) (x : WrittenLattice (n+1) δ) (hx : IsEncodingOf θ x U.lat) (v₀ : Place F)
    {planeScale : ℚ} (lo : 1 ≤ planeScale) (hi : planeScale ≤ primePowerCallTheta cap p (n+1) δ η)
    (laws : Laws (writtenPlaneSig (n+1))) (failure : ℝ)
    (plane : ∀ t, ∀ μ ∈ laws (writtenImprovementPlaneQuery (primePowerCallTheta cap p (n+1) δ η) t),
      μ.prob {reply | ¬WrittenPlaneReply.Correct θ (primePowerCallTheta cap p (n+1) δ η)
        (primePowerCallTheta_pow h) planeScale t reply} ≤ failure)
    (accurate : failure ≤ 1/32) (answers : AllowedAnswers (WrittenImprovementSig (n+1))) :
    let P := setting h
    let N := primePowerCalibration cap p (n+1)
    let Θ := thetaOf N δ P.D
    let R := smoothSchedulerKit θ U.lat ((n+1)*p) N P.M Θ T one x
    let row (v : Place F) : ∑ j, |v (θ j)| ≤ (((n+1)*p : ℕ) : ℝ) :=
      (Finset.sum_le_sum (fun j _ => short v j)).trans_eq (by simp [Nat.cast_mul])
    let X := smoothSchedulerComparisonModel (p := p) P rfl row B hB hT one hOne U x hx v₀
    let trim := TableSchedulerTrim ((n+1)*p) T one x
    ∀ q : (R.descSig ⊞ R.rootSig).Query, Sum.elim X.DescOk X.RootOk q →
    (smoothSchedulerHandler h U x D₀ T one planeScale q).Sure answers (X.tidy trim q) := by
  intro P N Θ R row X trim q dom
  let callΘ := primePowerCallTheta cap p (n+1) δ η
  classical
  cases q with
  | inl q =>
    obtain ⟨⟨g,j⟩,init,children,target⟩ := q
    have hg : g ∈ Set.Ioo 0 δ := ⟨dom.pos,dom.lt⟩
    change (smoothSchedulerDesc (θ := θ) h U x D₀ T one planeScale
      ⟨(g,j),init,children,target⟩).Sure _ _
    unfold smoothSchedulerDesc
    rw [dite_eq_left hg]
    have dyadic := primePowerCallTheta_pow h
    have callPos : 1 ≤ callΘ := Nat.succ_le_iff.2 (by exact_mod_cast dyadic.pos)
    obtain ⟨budget,count⟩ := smoothCallTheta_budget (NeZero.pos p) (Nat.succ_pos _) degree
      h dom.four_le dom.le
    have le : 2*j ≤ P.D := dom.le
    have cert := smoothTidyImprovement_abides (D := periodSchedulerSamplingRank (n+1) δ P.D)
      P rfl (primePowerCallTheta_twice h).le callPos hz row B hB D₀ cols
      (fun v j => by rw [hB]; exact short v j) hT one hOne U x hx v₀
      hg init children target budget count lo hi dyadic laws failure
      plane accurate
      (periodSchedulerSamplingRank_le (D := P.D) (by rw [cols_smul, cols_ω hg.1 hg.2.le, mul_one]; omega))
      (fun a => periodSchedulerSamplingRank_le (D := P.D)
        ((cols_nuOf_le hg.1 hg.2 (mem_Pset.1 a.2).1).trans (by omega))) answers
      ⟨dom.pos,dom.lt,dom.four_le,dom.le,dom.maj,dom.pieces,dom.pow,dom.hyp⟩
    intro a out
    have result := cert.1.sure _ (Alg.out_retry.1 out) a rfl
    exact ⟨fun _ => result.1 ⟨dom.pos,dom.lt,dom.four_le,dom.le,dom.maj,dom.pieces,dom.pow,dom.hyp⟩, result.2⟩
  | inr q =>
    have ask := smoothSchedulerRoot_spec P rfl hz B hB short degree
      hT one hOne U x hx v₀ q.1 q.2
      (fun a => periodSchedulerSamplingRank_le (D := P.D) ((cols_shape_le a).trans (by
        have cols := dom.2.1
        change 2 * q.1.cols ≤ P.D at cols
        omega))) (fun q => answers (.inl q)) dom
    intro r out
    have chosen := Alg.out_retry.1 (Alg.out_inl.1 out)
    have result := ask.1.sure _ chosen r rfl
    refine ⟨fun input => ?_, ?_⟩
    · obtain ⟨maj,root,scale⟩ := result.1 input
      exact ⟨maj, ⟨root,result.2⟩, scale⟩
    · exact smoothSquare_tidy p ((n+1)*p) T one x q.2 (fun q => answers (.inl q)) r chosen

end

end PrimeFiltration
