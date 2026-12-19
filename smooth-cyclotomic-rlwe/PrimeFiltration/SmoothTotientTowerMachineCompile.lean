import PrimeFiltration.SmoothTotientTowerMachineBody

namespace PrimeFiltration

open QL QL.P01 QL.Boot QL.Approx Matrix Module NumberField OneField
open scoped ENNReal

noncomputable def SmoothTowerMachineQuery.room {j : ℕ} (q : SmoothTowerMachineQuery (j+1)) : ℕ :=
  max q.origin.conductor (QL.room (2*q.lattice.1) (2*(setting q.parOk).D))

noncomputable abbrev SmoothTowerMachineBodyCtx :=
  Ctx.two (Σ j, SmoothTowerMachineQuery (j+1)) (fun w => InterfaceCode.q (S := smoothTowerMachineSig (w.1+1)) w.2)
    (fun w => w.2.room) (fun w => leafCount (w.2.1 : SmoothTowerMachineData))

set_option maxRecDepth 2200 in
set_option maxHeartbeats 5500000 in
theorem smoothTowerMachineBody_resources (cs : ℕ) :
    Feas SmoothTowerMachineBodyCtx (fun w => (baseAns cs).add (SmoothTowerMachineQuery.correct (j := w.1)))
      (fun w => w.2.body) ∧
    Vegas SmoothTowerMachineBodyCtx (fun w => (QL.gaussian cs).add (SmoothTowerMachineQuery.correct (j := w.1)))
      (fun w => w.2.body) (fun w => SmoothTowerMachineQuery.correct w.2) 1 := by
  let Γ := SmoothTowerMachineBodyCtx
  let j (w : Γ.ι) := w.1
  let q (w : Γ.ι) := w.2
  let x (w : Γ.ι) := (q w).origin
  let p (w : Γ.ι) := (x w).conductor
  let cap (w : Γ.ι) := (x w).cap
  let n (w : Γ.ι) := (x w).index (j w)
  let m (w : Γ.ι) := (q w).1.1
  let : ∀ w, NeZero (p w) := fun _ => inferInstance
  let : ∀ w, NeZero (m w) := fun w => inferInstanceAs (NeZero (q w).1.1)
  let : ∀ w, IsTotallyReal ((x w).field (j w)) := fun _ => inferInstance
  let : ∀ w, IsTotallyReal ((x w).field (j w+1)) := fun _ => inferInstance
  have hq : Poly Γ fun w => ((q w).1 : SmoothTowerMachineData) := ⟨.inp,PBd.two_of_two⟩
  have hp : PolyU Γ p := smoothTowerMachineData_conductor_poly hq
  have hm : PolyU Γ m := smoothTowerMachineData_dimension_poly hq
  have hg : Poly Γ fun w => (x w).exponents := hq.sigma_snd.snd.fst
  have hc : PolyU Γ cap := SmoothTowerOrigin.cap_poly hp hg
  have hj : Poly Γ j := (hq.sigma_snd.snd.snd.fst.nat_sub (QL.Poly.const 1)).congr fun w => by
    change (q w).1.level - 1 = j w
    rw [(q w).2.2]
    exact Nat.add_sub_cancel ..
  have table := writtenTowerTables_poly hp hj hg
  have d : PolyU Γ fun w => (x w).dimension (j w) := by
    simpa only [Enumeration.card_eq, Fintype.card_fin] using table.fst.snd.snd.enum_of_fun.enumCard
  have hn : PolyU Γ n := d.un_sub (Poly.un_const 1)
  have hn' := hn.un_succ
  have hDim : PolyU Γ fun w => ((x w).primitive.powerBasis ℚ).dim :=
    (Poly.un_totient hp).congr fun w => congrArg UnaryNumber.mk (x w).ambientDimension.symm
  obtain ⟨up,one⟩ := smoothTowerMachineStage_poly hq
  have mult : Poly Γ fun w => (x w).multiplication (j w) := by
    apply Poly.lam (PolyEnum.fin hn')
    apply Poly.lam (PolyEnum.fin hn'.weaken)
    apply Poly.lam (PolyEnum.fin hn'.weaken.weaken)
    exact ((table.fst.snd.fst.weaken.weaken.weaken.app (Poly.fin_cast Poly.var.weaken.weaken)).app
      (Poly.fin_cast Poly.var.weaken)).app (Poly.fin_cast Poly.var)
  have unit : Poly Γ fun w => (x w).unit (j w) := by
    apply Poly.lam (PolyEnum.fin hn')
    exact table.fst.snd.snd.weaken.app (Poly.fin_cast Poly.var)
  have into : Poly Γ fun w => (q w).childEmbedding := by
    apply Poly.lam (PolyEnum.fin hm)
    apply Poly.lam (PolyEnum.fin hn'.weaken)
    exact (table.snd.weaken.weaken.app
      (Poly.fin_cast Poly.var.weaken)).app (Poly.fin_cast Poly.var)
  have coords : Poly Γ fun w => (x w).coordinates (j w) := by
    apply Poly.lam (PolyEnum.fin hDim)
    apply Poly.lam (PolyEnum.fin hn'.weaken)
    exact (table.fst.fst.weaken.weaken.app (Poly.fin_cast Poly.var.weaken)).app (Poly.fin_cast Poly.var)
  obtain ⟨power,size⟩ := smoothTowerMachineReply_uniform
  let good := fun w : Γ.ι => (q w).parOk
  have space : Roomy Γ (fun w => 2*(q w).lattice.1) (fun w => (setting (good w)).D) := PBd.one_of_two.of_le fun _ => le_max_right _ _
  have reply := fun w : Γ.ι => size (x w) (j w)
  have data : Poly Γ fun w => (q w).read.1 := hq.sigma_snd.snd.snd.snd
  obtain ⟨bounded, E, hE, events⟩ := smoothTowerBody_resources (Γ := Γ) cs power
    (fun w => (x w).primitive) (fun w => (x w).included (j w)) (fun w => (x w).basis (j w))
    (fun w => (x w).basis_value (j w)) (fun w => (q w).basis) (fun w => (q w).basis_localizes)
    (fun w => (x w).basis_short (j w)) (fun w => ((x w).index_succ (j w)).trans_le ((x w).dimensions (j w)).2)
    (fun w => (x w).basis_coordinates (j w)) (fun w => (q w).unit_eq) (fun w => (x w).basis_unit (j w))
    (fun w => (q w).products) (fun w => (x w).basis_product (j w)) (fun w => (q w).childEmbedding_correct)
    (fun _ => Classical.choice inferInstance) (fun w => (x w).large) (fun w => (q w).short_basis)
    reply (fun w => (x w).relative (j w)) hc hp hn hm hDim coords up mult into one unit data good space
  let f w := smoothTowerMachineForward (x w) (j w) (q w).childLevel
  have forward := smoothTowerMachineForward_feas (Γ := Γ) cs power
    (fun w => (q w).childLevel) hp hg hn' hj reply
  have feas : Feas Γ (fun w => (baseAns cs).add (SmoothTowerMachineQuery.correct (j := j w))) (fun w => (q w).body) :=
    bounded.subst_asked (h := f) (forward.le (Ctx.Le.query_mono fun _ _ _ => trivial))
      (fun w a _ => smoothTowerMachineForward_sure cs (x w) (j w) (q w).childLevel a)
      (fun w a _ => smoothTowerMachineForward_event (x w) (j w) (q w).childLevel a)
  exact ⟨feas, feas.vegas (fun w => (q w).body_sure cs)
    ⟨E,hE,fun w => (smoothTowerMachineForward_events cs (x w) (j w) (q w).childLevel (q w).localBody).trans (events w)⟩⟩

theorem smoothTowerMachineBody_vegas (cs : ℕ) :
    Vegas SmoothTowerMachineBodyCtx (fun w => (QL.gaussian cs).add (SmoothTowerMachineQuery.correct (j := w.1)))
      (fun w => w.2.body) (fun w => SmoothTowerMachineQuery.correct w.2) 1 :=
  (smoothTowerMachineBody_resources cs).2

/-- The bottom case and the proper step compile to one self-recursive program. -/
theorem smoothTowerMachineCompiled_exists (cs : ℕ) :
    ∃ᵈ R : BinaryTree,
      (∃ Y Z, PBd ⟨(smoothTowerMachineSig 0).Query,InterfaceCode.q,
          fun q => leafCount (q.1 : SmoothTowerMachineData)⟩ Y ∧
        PBd ⟨(smoothTowerMachineSig 0).Query,InterfaceCode.q,
          fun q => leafCount (q.1 : SmoothTowerMachineData)⟩ Z ∧
        ∀ q : SmoothTowerMachineQuery 0,
          Solves (QL.gaussian cs) R (InterfaceCode.q (S := smoothTowerMachineSig 0) q)
            (smoothTowerMachineBase q) (SmoothTowerMachineQuery.correct q) (Y q) ∧
          Thrifty (baseAns cs) R (InterfaceCode.q (S := smoothTowerMachineSig 0) q) (smoothTowerMachineBase q) (Z q)) ∧
      ∃ Y Z, PBd SmoothTowerMachineBodyCtx Y ∧ PBd SmoothTowerMachineBodyCtx Z ∧
        ∀ j (q : SmoothTowerMachineQuery (j+1)),
          SolvesOutside (QL.gaussian cs) (SmoothTowerMachineQuery.correct (j := j)) R R
            (InterfaceCode.q (S := smoothTowerMachineSig (j+1)) q) q.body (SmoothTowerMachineQuery.correct q) (Y ⟨j,q⟩) ∧
          ThriftyOutside (baseAns cs) (SmoothTowerMachineQuery.correct (j := j)) R R
            (InterfaceCode.q (S := smoothTowerMachineSig (j+1)) q) q.body (Z ⟨j,q⟩) :=
  Vegas.exists_self (T := smoothTowerMachineSig) (cor := fun j => SmoothTowerMachineQuery.correct (j := j))
    (m := fun _ q => leafCount (q.1 : SmoothTowerMachineData)) (w := fun q => q.2.room)
    smoothTowerMachineQuery_zero_poly (smoothTowerMachineBase_vegas cs) (smoothTowerMachineBody_vegas cs)

end PrimeFiltration
