import PrimeFiltration.PeriodTowerProperVegas
import PrimeFiltration.PeriodTowerBaseVegas

namespace PrimeFiltration.OneField

open QL QL.Approx QL.Boot

noncomputable def periodTowerProperRoom {k : ℕ} (q : PeriodTowerQuery (k+1)) : ℕ :=
  max q.1.conductor (room (2*(periodTowerCanonicalInput q).1)
    (2*(periodSchedulerSetting (periodTowerProperCoreOk q)).D))

abbrev PeriodTowerBaseCtx : Ctx :=
  ⟨PeriodTowerQuery 0, InterfaceCode.q (S := periodTowerSig 0), fun q => leafCount (q.1 : PeriodTowerPlaneData)⟩

noncomputable abbrev PeriodTowerProperCtx : Ctx :=
  .two (Σ k, PeriodTowerQuery (k+1)) (fun q => InterfaceCode.q (S := periodTowerSig (q.1+1)) q.2)
    (fun q => periodTowerProperRoom q.2) (fun q => leafCount (q.2.1 : PeriodTowerPlaneData))

theorem periodTowerProperCtx_conductor : PolyU PeriodTowerProperCtx fun i => (i.2.1 : PeriodTowerPlaneData).conductor := by
  have hq : Poly PeriodTowerProperCtx fun i => (i.2.1 : PeriodTowerPlaneData) := ⟨.inp,PBd.two_of_two⟩
  exact PolyU.of_bd hq.sigma_snd.fst (PBd.one_of_two.of_le fun i => le_max_left _ _)

theorem periodTowerProperCtx_room :
    Roomy PeriodTowerProperCtx (fun i => 2*(periodTowerCanonicalInput i.2).1)
      fun i => (periodSchedulerSetting (periodTowerProperCoreOk i.2)).D :=
  PBd.one_of_two.of_le fun _ => le_max_right _ _

/-- One checked executable text dispatches between the degree-one base
and the proper step and invokes itself for the lower-stage calls. -/
theorem periodTowerCompiled_exists (cs : ℕ) :
    ∃ᵈ R : BinaryTree,
      (∃ Y Z, PBd PeriodTowerBaseCtx Y ∧ PBd PeriodTowerBaseCtx Z ∧ ∀ q,
        Solves (QL.gaussian cs) R (InterfaceCode.q (S := periodTowerSig 0) q)
          (periodTowerCanonicalBase q) (periodTowerCorrect 0 q) (Y q) ∧
        Thrifty (baseAns cs) R (InterfaceCode.q (S := periodTowerSig 0) q) (periodTowerCanonicalBase q) (Z q)) ∧
      ∃ Y Z, PBd PeriodTowerProperCtx Y ∧ PBd PeriodTowerProperCtx Z ∧ ∀ k q,
        SolvesOutside (QL.gaussian cs) (periodTowerCorrect k) R R
          (InterfaceCode.q (S := periodTowerSig (k+1)) q) (periodTowerProperBody q)
          (periodTowerCorrect (k+1) q) (Y ⟨k,q⟩) ∧
        ThriftyOutside (baseAns cs) (periodTowerCorrect k) R R
          (InterfaceCode.q (S := periodTowerSig (k+1)) q) (periodTowerProperBody q) (Z ⟨k,q⟩) := by
  have hq : Poly PeriodTowerProperCtx fun i => (i.2.1 : PeriodTowerPlaneData) := ⟨.inp,PBd.two_of_two⟩
  have high := periodTowerProperBody_vegas (Γ := PeriodTowerProperCtx) cs hq periodTowerProperCtx_conductor
    periodTowerProperCtx_room
  exact Vegas.exists_self (T := periodTowerSig) (cor := periodTowerCorrect)
    (m := fun _ q => leafCount (q.1 : PeriodTowerPlaneData)) (w := fun q => periodTowerProperRoom q.2)
    periodTowerQuery_zero_poly (periodTowerCanonicalBase_vegas cs) high

end PrimeFiltration.OneField
