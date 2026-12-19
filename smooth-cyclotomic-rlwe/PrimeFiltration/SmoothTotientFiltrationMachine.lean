import PrimeFiltration.SmoothTotientFiltrationForward
import PrimeFiltration.SmoothTotientTowerMachineAnswer
import PrimeFiltration.SmoothTotientTowerMachineIntegers
import PrimeFiltration.SmoothTotientTowerMachineCap

namespace PrimeFiltration

open QL QL.P01 QL.Approx QL.Boot NumberField Module Matrix OneField
open scoped ENNReal

/-- Send the plane requests of the exact filtration program to a written
tower, preserving the original field on each request. -/
noncomputable def smoothTowerFiltrationOpen (x : SmoothTowerOrigin) (j : ℕ)
    (depth : j ≤ Nat.log 2 x.conductor) {δ : ℕ}
    (ok : ParOk (primePowerCalibration x.cap x.conductor (x.index j+1), δ,
      periodExactTolerance (x.index j+1))) (w : WrittenLattice (x.index j+1) δ) :
    Alg (SamplingAndCoins ⊞ smoothTowerMachineSig j) (List (List (List ℤ))) :=
  (smoothFiltrationForward ok (x.rationalBasis j) (x.multiplication j) (x.integralCoordinates j) w).subst
    (smoothTowerMachineForward x j depth)

theorem smoothTowerFiltrationOpen_abides (cs : ℕ) (x : SmoothTowerOrigin) (j : ℕ)
    (depth : j ≤ Nat.log 2 x.conductor) {δ : ℕ}
    (ok : ParOk (primePowerCalibration x.cap x.conductor (x.index j+1), δ,
      periodExactTolerance (x.index j+1))) (U : LatData (x.field j) (Fin δ))
    (w : WrittenLattice (x.index j+1) δ) (enc : IsEncodingOf (x.rationalBasis j) w U.lat) :
    (smoothTowerFiltrationOpen x j depth ok w).Abides ((baseAns cs).add SmoothTowerMachineQuery.correct)
      (Sum.elim (OnInstance (periodSchedulerSamplingRank (x.index j+1) δ (setting ok).D))
        fun q => q.origin = x) (IsFiltrationOver (x.rationalBasis j) w U.lat) := by
  have spec := smoothFiltrationForward_abides ok x.primitive (x.basis j) (x.integralCoordinates j)
    (x.integralCoordinates_spec j)
    (fun v k => (x.basis_value j k).symm ▸ x.basis_short j v k)
    ((x.index_succ j).trans_le (x.dimensions j).2)
    (x.basis_product j) U w enc (Classical.choice inferInstance) (baseAns cs)
  let forward := smoothTowerMachineForward x j depth
  refine ⟨spec.sure.subst_asked (h := forward) (fun r _ => smoothTowerMachineForward_sure cs x j depth r),?_⟩
  refine Alg.Asks.subst_asked (h := forward) (fun r _ => smoothTowerMachineForward_sure cs x j depth r) ?_
  intro r reached
  have seen := spec.asks r reached
  cases r with
  | inl r => exact Alg.Asks.ask seen
  | inr r => exact Alg.Asks.ask (packMachinePlane_origin _ _ _ _ _ r)

set_option maxRecDepth 1900 in
set_option maxHeartbeats 5200000 in
theorem smoothTowerFiltrationOpen_resources {Γ : Ctx} {x : Γ.ι → SmoothTowerOrigin} {j δ : Γ.ι → ℕ}
    (cs : ℕ) (depth : ∀ i, j i ≤ Nat.log 2 (x i).conductor)
    {U : ∀ i, LatData ((x i).field (j i)) (Fin (δ i))}
    {w : ∀ i, WrittenLattice ((x i).index (j i)+1) (δ i)}
    (enc : ∀ i, IsEncodingOf ((x i).rationalBasis (j i)) (w i) (U i).lat)
    (ok : ∀ i, ParOk (primePowerCalibration (x i).cap (x i).conductor ((x i).index (j i)+1), δ i,
      periodExactTolerance ((x i).index (j i)+1)))
    (hp : PolyU Γ fun i => (x i).conductor) (hg : Poly Γ fun i => (x i).exponents)
    (hj : Poly Γ j) (hδ : PolyU Γ δ) (hw : Poly Γ w)
    (space : Roomy Γ δ fun i => (setting (ok i)).D)
    (matrixRoom : PBd Γ fun i => (leastCyclotomicSplitPrime (x i).conductor)^(δ i*δ i)) :
    let code i := smoothTowerFiltrationOpen (x i) (j i) (depth i) (ok i) (w i)
    let ans i := SmoothTowerMachineQuery.correct (j := j i)
    Feas Γ (fun i => (baseAns cs).add (ans i)) code ∧
    ∃ E, PBd Γ E ∧ ∀ i, (code i).events ((QL.gaussian cs).add (ans i)).laws ≤ (E i : ℝ≥0∞) := by
  intro code ans
  let n i := (x i).index (j i)
  let : ∀ i, NeZero (x i).conductor := fun _ => inferInstance
  let : ∀ i, IsTotallyReal ((x i).field (j i)) := fun _ => inferInstance
  let : ∀ i, Field ((x i).Ambient) := fun _ => inferInstance
  let : ∀ i, NumberField ((x i).Ambient) := fun _ => inferInstance
  let : ∀ i, IsCyclotomicExtension {(x i).conductor} ℚ ((x i).Ambient) := fun _ => inferInstance
  have large (i : Γ.ι) : 2 ≤ (x i).conductor := (x i).large.le
  have hc := SmoothTowerOrigin.cap_poly hp hg
  have table := writtenTowerTables_poly hp hj hg
  have d : PolyU Γ fun i => (x i).dimension (j i) := by
    simpa only [Enumeration.card_eq, Fintype.card_fin] using table.fst.snd.snd.enum_of_fun.enumCard
  have hn : PolyU Γ n := d.un_sub (Poly.un_const 1)
  have hn' := hn.un_succ
  have hDim : PolyU Γ fun i => ((x i).primitive.powerBasis ℚ).dim :=
    (Poly.un_totient hp).congr fun i => congrArg UnaryNumber.mk (x i).ambientDimension.symm
  have hT : Poly Γ fun i => (x i).multiplication (j i) := by
    apply Poly.lam (PolyEnum.fin hn')
    apply Poly.lam (PolyEnum.fin hn'.weaken)
    apply Poly.lam (PolyEnum.fin hn'.weaken.weaken)
    exact ((table.fst.snd.fst.weaken.weaken.weaken.app (Poly.fin_cast Poly.var.weaken.weaken)).app
      (Poly.fin_cast Poly.var.weaken)).app (Poly.fin_cast Poly.var)
  have coords : Poly Γ fun i => (x i).coordinates (j i) := by
    apply Poly.lam (PolyEnum.fin hDim)
    apply Poly.lam (PolyEnum.fin hn'.weaken)
    exact (table.fst.fst.weaken.weaken.app (Poly.fin_cast Poly.var.weaken)).app (Poly.fin_cast Poly.var)
  have num : Poly (Γ.all fun _ => ℚ) fun i => i.2.1.num := Poly.var.rat_num
  have hC : Poly Γ fun i => (x i).integralCoordinates (j i) := by
    change Poly Γ fun i => ((x i).coordinates (j i)).map Rat.num
    exact coords.matrix_map (φ := fun _ => Rat.num) num
  obtain ⟨power,size⟩ := smoothTowerMachineReply_uniform
  obtain ⟨base,_,E,hE,events⟩ :=
    smoothFiltrationForward_resources (Γ := Γ) cs power (fun i => (x i).primitive) (fun i => (x i).basis (j i))
      (fun i => (x i).integralCoordinates_spec (j i))
      (fun i v k => ((x i).basis_value (j i) k).symm ▸ (x i).basis_short (j i) v k)
      (fun i => ((x i).index_succ (j i)).trans_le ((x i).dimensions (j i)).2)
      (fun i => (x i).basis_product (j i)) enc (fun _ => Classical.choice inferInstance)
      ok space hc hp hn hδ large matrixRoom hC hDim hT hw (fun i => size (x i) (j i))
  let forward i := smoothTowerMachineForward (x i) (j i) (depth i)
  have f := smoothTowerMachineForward_feas (Γ := Γ) cs power depth hp hg hn' hj (fun i => size (x i) (j i))
  have check i r := smoothTowerMachineForward_sure cs (x i) (j i) (depth i) r
  have feas : Feas Γ (fun i => (baseAns cs).add (ans i)) code :=
    base.subst_asked (h := forward) (f.le (Ctx.Le.query_mono fun _ _ _ => trivial))
      (fun i r _ => check i r) (fun i r _ => smoothTowerMachineForward_event (x i) (j i) (depth i) r)
  exact ⟨feas,E,hE,fun i => (smoothTowerMachineForward_events cs (x i) (j i) (depth i) _).trans (events i)⟩

set_option maxRecDepth 1900 in
set_option maxHeartbeats 5200000 in
theorem smoothTowerFiltrationClosed_vegas {Γ : Ctx} {x : Γ.ι → SmoothTowerOrigin} {j δ : Γ.ι → ℕ}
    (cs : ℕ) (depth : ∀ i, j i ≤ Nat.log 2 (x i).conductor)
    {U : ∀ i, LatData ((x i).field (j i)) (Fin (δ i))}
    {w : ∀ i, WrittenLattice ((x i).index (j i)+1) (δ i)}
    (enc : ∀ i, IsEncodingOf ((x i).rationalBasis (j i)) (w i) (U i).lat)
    (ok : ∀ i, ParOk (primePowerCalibration (x i).cap (x i).conductor ((x i).index (j i)+1), δ i,
      periodExactTolerance ((x i).index (j i)+1)))
    (hp : PolyU Γ fun i => (x i).conductor) (hg : Poly Γ fun i => (x i).exponents)
    (hj : Poly Γ j) (hδ : PolyU Γ δ) (hw : Poly Γ w)
    (space : Roomy Γ δ fun i => (setting (ok i)).D)
    (matrixRoom : PBd Γ fun i => (leastCyclotomicSplitPrime (x i).conductor)^(δ i*δ i)) :
    let code i := (smoothTowerFiltrationOpen (x i) (j i) (depth i) (ok i) (w i)).answer
      (smoothTowerMachineProgram.run (j i))
    ∃ a e : ℕ, (PBd Γ fun i => smoothTowerMachineCap a (x i).conductor (x i).cap) →
      let H i := smoothTowerMachineCap a (x i).conductor (x i).cap
      (Vegas Γ (fun _ => QL.gaussian cs) code
        (fun i => IsFiltrationOver ((x i).rationalBasis (j i)) (w i) (U i).lat)
        (fun i => ↑(periodTowerTime (H i) e (j i) 1 + 1 : ℕ))) ∧
      ∀ i, (code i).Asks (baseAns cs)
        (OnInstance (max (periodSchedulerSamplingRank ((x i).index (j i)+1) (δ i) (setting (ok i)).D) (H i))) := by
  intro code
  obtain ⟨R,a,e,resource⟩ := smoothTowerMachineRunResources_exists cs
  have cert i := smoothTowerFiltrationOpen_abides cs (x i) (j i) (depth i) (ok i) (U i) (w i) (enc i)
  obtain ⟨base,cost⟩ := smoothTowerFiltrationOpen_resources cs depth enc ok hp hg hj hδ hw space matrixRoom
  have outer := base.vegas (fun i => (cert i).sure) cost
  refine ⟨a,e,fun room => ?_⟩
  exact smoothTowerClose_vegas cs R a e resource outer (fun i => (cert i).asks)
    (PBd.of_le hp.bd fun i => (depth i).trans (Nat.log_le_self _ _))
    room (fun i => (smoothTowerMachineCap_bounds a (x i)).1)
    (fun i => (smoothTowerMachineCap_bounds a (x i)).2)

end PrimeFiltration
