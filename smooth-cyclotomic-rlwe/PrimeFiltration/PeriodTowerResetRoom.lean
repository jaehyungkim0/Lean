import PrimeFiltration.PeriodTowerCompile
import PrimeFiltration.PeriodTowerReset

namespace PrimeFiltration.OneField

open QL QL.Approx QL.Boot

theorem periodTowerData_degree_le {w : PeriodTowerPlaneData} (h : w.Valid) : w.1 ≤ w.conductor := by
  have pos : 0 < (w.conductor-1)/2 := by have := h.odd; omega
  have le := Nat.le_of_dvd pos h.degree_dvd
  omega

/-- The local proof of a reset cap reads the conductor and degree in
unary. Its size budget contains only the local room and conductor. -/
noncomputable def periodTowerResetCtx : Ctx :=
  ⟨Σ k, PeriodTowerQuery (k+1),
    fun q => enc (UnaryNumber.mk q.2.1.conductor, UnaryNumber.mk q.2.1.1),
    fun q => periodTowerProperRoom q.2⟩

theorem periodTowerResetCtx_poly :
    Poly periodTowerResetCtx fun q => (UnaryNumber.mk q.2.1.conductor, UnaryNumber.mk q.2.1.1) := by
  refine ⟨.inp,((PBd.const 2).mul (PBd.sz.add (.const 1))).of_le fun q => ?_⟩
  change leafCount (UnaryNumber.mk q.2.1.conductor, UnaryNumber.mk q.2.1.1) ≤ _
  rw [leafCount_pair,leafCount_un_mk,leafCount_un_mk]
  have p : q.2.1.conductor ≤ periodTowerProperRoom q.2 := le_max_left _ _
  have n := (periodTowerData_degree_le q.2.2.1).trans p
  change (q.2.1.conductor+1) + (q.2.1.1+1) ≤ 2*(periodTowerProperRoom q.2+1)
  omega

set_option maxHeartbeats 3000000 in
theorem periodTowerResetRoom_bounded :
    ∃ B, PBd periodTowerResetCtx B ∧ ∀ (i : periodTowerResetCtx.ι) (w : PeriodTowerPlaneData),
      w.conductor = i.2.1.conductor → w.1 = (periodTowerChildFieldData i.2.1).1 →
      w.scale = periodTowerProperCoreTheta i.2 → w.Valid → 1 + leafCount w ≤ B i := by
  let Γ := periodTowerResetCtx
  let p (i : Γ.ι) := i.2.1.conductor
  let m (i : Γ.ι) := i.2.1.1
  let n (i : Γ.ι) := (periodTowerChildFieldData i.2.1).1
  let d (i : Γ.ι) := (periodTowerCanonicalInput i.2).1
  let ok (i : Γ.ι) := periodTowerProperCoreOk i.2
  have hp : PolyU Γ p := periodTowerResetCtx_poly.fst
  have hm : PolyU Γ m := periodTowerResetCtx_poly.snd
  have hn : PolyU Γ n := (periodTowerNextDegree_poly hm).congr fun i => by
    congr 1
    exact (periodTowerChildIndex_degree (periodTowerProper_degree i.2)).symm
  have hd : PolyU Γ d := hm.un_minFac.congr fun i => by
    congr 1
    exact (periodTowerProperCore_rank i.2).symm
  have room : Roomy Γ (fun i => 2*d i) fun i => (periodSchedulerSetting (ok i)).D :=
    PBd.sz.of_le fun _ => le_max_right _ _
  have setting := periodSchedulerSetting_poly hp hn ((Poly.un_const 2).un_mul hd) (Poly.const 1) ok room
  have hΘ : Poly Γ fun i => periodTowerProperCoreTheta i.2 := periodSchedulerCallTheta_poly setting.2.2.2
  exact periodTowerReset_bounded hp.toPoly hn hΘ (fun i => i.2.2.1.prime.pos)
    (fun i => Nat.succ_le_iff.1 (periodSchedulerCallTheta_ge_one (ok i)))

end PrimeFiltration.OneField
