import SubexponentialFiltration.WeakTowerResources
import SubexponentialFiltration.DyadicBudget

namespace SubexponentialFiltration

open QL QL.P01 PrimeFiltration OneField
open scoped ENNReal

noncomputable def weakTowerLength (j : ℕ) (q : WeakTowerQuery j) : ℕ := leafCount (q.1 : WeakTowerData)

noncomputable def weakTowerWork (j : ℕ) (q : WeakTowerQuery j) : ℕ :=
  weakTowerLength j q + if j = 0 then 2^(weakInstanceBlock q.1.1+1) else 0

noncomputable abbrev weakTowerBaseCtx : Ctx :=
  ⟨WeakTowerQuery 0,InterfaceCode.q (S := weakTowerSig 0),weakTowerWork 0⟩

noncomputable abbrev weakTowerBodyCtx : Ctx :=
  .two (Σ j : ℕ, WeakTowerQuery (j+1))
    (fun p => InterfaceCode.q (S := weakTowerSig (p.1+1)) p.2) (fun _ => 0)
    (fun p => weakTowerWork (p.1+1) p.2)

theorem weakTowerLevel_poly :
    Poly ⟨Σ j, WeakTowerQuery j, fun p => InterfaceCode.q (S := weakTowerSig p.1) p.2,
      fun p => weakTowerWork p.1 p.2⟩ (fun p => p.1 = 0) := by
  have given : Poly ⟨Σ j, WeakTowerQuery j, fun p => InterfaceCode.q (S := weakTowerSig p.1) p.2,
      fun p => weakTowerWork p.1 p.2⟩ (fun p => (p.2.1 : WeakTowerData)) :=
    ⟨.inp,PBd.sz.of_le (fun _ => Nat.le_add_right _ _)⟩
  exact (given.sigma_snd.fst.eq (QL.Poly.const 0)).congr (fun p => by rw [p.2.2.2])

theorem weakTowerOrigin_arithmetic (o : SmoothTowerOrigin) :
    2 ≤ o.conductor.totient ∧ weakTowerDegree o ≤ o.conductor.totient ∧
      o.conductor ≤ 2*o.conductor.totient^2 := by
  refine ⟨Nat.le_of_dvd (Nat.totient_pos.mpr (NeZero.pos _))
    (even_iff_two_dvd.mp (Nat.totient_even o.large)), ?_, conductor_le_two_totient_sq _⟩
  rw [weakTowerDegree,o.index_succ, (o.dimensions (weakTowerStage o)).1,
    ← o.ambientDimension, ← (o.primitive.powerBasis ℚ).finrank]
  exact LinearMap.finrank_le_finrank_of_injective
    (f := (o.field (weakTowerStage o)).val.toLinearMap) (o.field (weakTowerStage o)).val.injective

private theorem power_clog_bound {N : ℕ} (h : 2 ≤ N) (c : ℕ) :
    2^(c*Nat.clog 2 (2*N)) ≤ (4*N)^c := by
  have lower : 1 ≤ Nat.clog 2 (2*N) := by
    have le := Nat.le_pow_clog (by decide : 1 < 2) (2*N)
    by_contra! z
    have zero : Nat.clog 2 (2*N) = 0 := by omega
    rw [zero,pow_zero] at le
    omega
  have bound : 2^Nat.clog 2 (2*N) ≤ 4*N := by
    have strict := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) (by omega : 1 < 2*N)
    have upper := Nat.mul_le_mul_left 2 strict.le
    rw [← pow_succ',show (Nat.clog 2 (2*N)).pred + 1 = Nat.clog 2 (2*N) from Nat.succ_pred_eq_of_pos (show 0 < Nat.clog 2 (2*N) from lower)] at upper
    exact upper.trans_eq (by ring)
  rw [Nat.mul_comm,pow_mul]
  exact Nat.pow_le_pow_left bound c

theorem weakTowerBase_vegas (cs : ℕ) :
    Vegas weakTowerBaseCtx (fun _ => QL.gaussian cs) weakTowerBase (weakTowerCorrect 0) 1 := by
  have data : Poly weakTowerBaseCtx (fun q => (q.1 : WeakTowerData)) :=
    ⟨.inp,PBd.sz.of_le (fun _ => Nat.le_add_right _ _)⟩
  have cap : PBd weakTowerBaseCtx (fun q => 2^(weakInstanceBlock q.1.1+1)) :=
    PBd.sz.of_le (fun q => by
      change _ ≤ weakTowerLength 0 q + if (0 : ℕ) = 0 then _ else _
      simp)
  have feas := weakTowerBase_resources cs data cap
  obtain ⟨hp,_,_,_,_,_⟩ := weakTowerOrigin_fields_poly data.sigma_fst
  have hN := Poly.un_totient hp
  obtain ⟨c,bound⟩ := scheduledSeedBudget 0
  refine feas.vegas (weakTowerBase_sure cs) ⟨fun q => (4*q.1.1.conductor.totient)^c,
    ((PBd.const 4).mul hN.bd).pow c, fun q => ?_⟩
  let o := q.1.1
  obtain ⟨Npos,deg,m⟩ := weakTowerOrigin_arithmetic o
  have e := classicalPlaneSeed_events o.conductor (weakInstanceBlock o) 6
    (o.multiplication (weakTowerStage o)) (o.unit (weakTowerStage o)) (weakInstanceQuality o 0) q.1.2.2
  exact (Alg.events_mono (fun _ _ _ => trivial)).trans (e.trans (Nat.cast_le.2
    ((Nat.le_succ _).trans ((bound _ _ _ 0 Npos deg m (Nat.zero_le _)).trans (power_clog_bound Npos c)))))

theorem weakTowerBody_vegas (cs : ℕ) :
    Vegas weakTowerBodyCtx (fun p => (QL.gaussian cs).add (weakTowerCorrect p.1))
      (fun p => weakTowerBody p.1 p.2) (fun p => weakTowerCorrect (p.1+1) p.2) 1 := by
  have data : Poly weakTowerBodyCtx (fun p => (p.2.1 : WeakTowerData)) :=
    ⟨.inp,PBd.two_of_two.of_le (fun _ => Nat.le_add_right _ _)⟩
  obtain ⟨hp,_,_,_,_,_⟩ := weakTowerOrigin_fields_poly data.sigma_fst
  have hN := Poly.un_totient hp
  obtain ⟨c,bound⟩ := scheduledNodeBudget (4*weakGainExponent)
  let E (p : weakTowerBodyCtx.ι) := (4*p.2.1.1.conductor.totient)^c
  refine (weakTowerBody_feas cs data).vegas (fun p => weakTowerBody_sure cs p.1 p.2)
    ⟨E,((PBd.const 4).mul hN.bd).pow c, fun p => ?_⟩
  let o := p.2.1.1
  let N := o.conductor.totient
  let J := gainLastIndex N weakGainExponent
  obtain ⟨Npos,deg,m⟩ := weakTowerOrigin_arithmetic o
  have jcap : J ≤ 2^((4*weakGainExponent)*Nat.clog 2 (2*N)) := by
    unfold J gainLastIndex gainDyadicBase
    rw [← pow_mul,Nat.mul_comm (Nat.clog 2 (2*N))]
    exact Nat.div_le_self _ _
  have events := weakPlaneBody_events o.conductor J (gainDyadicBase N^weakGainExponent)
    (weakInstanceQuality o) (o.coordinates (weakTowerStage o)) (o.multiplication (weakTowerStage o))
    (o.unit (weakTowerStage o)) p.1 p.2.1.2.2
  have forward (r : (PlaneBodySig (weakTowerDegree o)).Query) :
      (weakTowerForward p.1 o r).events (.on ⊤) ≤ 1 := by
    cases r with
    | inl r => exact Alg.events_ask _ _
    | inr r =>
      by_cases valid : WeakTowerData.Valid ⟨o,p.1,r⟩
      · rw [weakTowerForward_inr p.1 o r valid]
        exact Alg.events_ask _ _
      · simp only [weakTowerForward,dite_eq_right valid,Alg.events,Alg.wp_pure]
        norm_num
  have comp := Alg.events_subst_le (t := weakTowerLocalBody p.1 p.2)
    (h := weakTowerForward p.1 o) (ans := ⊤) (ans' := ⊤) (r := 1)
    (fun _ _ _ _ => trivial) (fun r _ => forward r)
  refine (Alg.events_mono (fun _ _ _ => trivial)).trans (comp.trans ?_)
  have top := (bound N _ _ J Npos deg m jcap).trans (power_clog_bound Npos c)
  rw [one_add_one_eq_two]
  refine (mul_le_mul' le_rfl events).trans ?_
  rw [show (2 : ℝ≥0∞) = ((2 : ℕ) : ℝ≥0∞) by simp,← Nat.cast_mul]
  have jOne : 1 ≤ J := (weakQualityDepth_bounds (n := weakTowerDegree o) (m := o.conductor)
    (k := weakInstanceBlock o) Npos weakGainExponent_pos).1
  exact Nat.cast_le.2 (((Nat.mul_le_mul_left 2 (planeBodyEvents_le jOne)).trans
    (Nat.le_add_right _ 2)).trans top)

theorem weakTowerCompiled_exists (cs : ℕ) :
    ∃ᵈ R : BinaryTree,
      (∃ Y Z, PBd weakTowerBaseCtx Y ∧ PBd weakTowerBaseCtx Z ∧ ∀ q,
        Solves (QL.gaussian cs) R (InterfaceCode.q (S := weakTowerSig 0) q)
          (weakTowerBase q) (weakTowerCorrect 0 q) (Y q) ∧
        Thrifty (baseAns cs) R (InterfaceCode.q (S := weakTowerSig 0) q) (weakTowerBase q) (Z q)) ∧
      ∃ Y Z, PBd weakTowerBodyCtx Y ∧ PBd weakTowerBodyCtx Z ∧ ∀ j q,
        SolvesOutside (QL.gaussian cs) (weakTowerCorrect j) R R (InterfaceCode.q (S := weakTowerSig (j+1)) q)
          (weakTowerBody j q) (weakTowerCorrect (j+1) q) (Y ⟨j,q⟩) ∧
        ThriftyOutside (baseAns cs) (weakTowerCorrect j) R R (InterfaceCode.q (S := weakTowerSig (j+1)) q)
          (weakTowerBody j q) (Z ⟨j,q⟩) :=
  Vegas.exists_self (T := weakTowerSig) (cor := weakTowerCorrect) (m := weakTowerWork)
    (w := fun _ => 0) weakTowerLevel_poly (weakTowerBase_vegas cs) (weakTowerBody_vegas cs)

end SubexponentialFiltration
