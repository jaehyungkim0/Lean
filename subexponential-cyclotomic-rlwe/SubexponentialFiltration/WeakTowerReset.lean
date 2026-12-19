import SubexponentialFiltration.WeakTowerCompile
import SubexponentialFiltration.WeakTowerBounds

namespace SubexponentialFiltration

open QL QL.P01 PrimeFiltration OneField

def IsFreeTowerPlane (o : SmoothTowerOrigin) (r : GeneralPlaneRequest (weakTowerDegree o)) : Prop :=
  ∃ j ≤ weakInstanceDepth o, ∃ w,
    BinaryShearInputs o.conductor (gainLastIndex o.conductor.totient weakGainExponent)
      (weakInstanceQuality o j) w ∧
    r = (tableWrittenFreePlane (o.multiplication (weakTowerStage o)) (o.unit (weakTowerStage o)) w,w.2.2)

theorem freeTowerPlane_small {Γ : Ctx} {o : Γ.ι → SmoothTowerOrigin}
    (origin : Poly Γ o) :
    Small Γ (fun i => GeneralPlaneRequest (weakTowerDegree (o i))) (fun i => IsFreeTowerPlane (o i)) := by
  obtain ⟨hm,_,hn,_,hT,ho⟩ := weakTowerOrigin_fields_poly origin
  have hN := Poly.un_totient hm
  have hk := chooseBlock_polyU hN
  have depth := weakQualityDepth_polyU weakGainExponent hN.toPoly hn hm.toPoly hk.toPoly
  let Δ := Γ.ext (fun _ => ℕ) (fun i j => j ≤ weakInstanceDepth (o i))
  have lev : PolyU Δ (fun i => i.2.1) := PolyU.of_le Poly.var depth.weaken (fun i => i.2.2)
  have quality := weakQuality_poly hN.toPoly.weaken hn.weaken hm.toPoly.weaken hk.toPoly.weaken lev
  let room := gainLastIndex_polyU weakGainExponent hN
  refine ((Small.nat_le depth.toPoly).bind
    (β := fun i => GeneralPlaneRequest (weakTowerDegree (o i)))
    (freePlaneChild_small (Γ := Δ) hn.weaken hm.toPoly.weaken room.toPoly.weaken quality hT.weaken ho.weaken)).mono ?_
  exact fun _ _ ⟨j,le,w,good,eq⟩ => ⟨j,le,w,good,eq⟩

theorem weakTowerFreeSize {Γ : Ctx} {o : Γ.ι → SmoothTowerOrigin}
    (origin : Poly Γ o) :
    ∃ H, PBd Γ H ∧ ∀ i r, IsFreeTowerPlane (o i) r → leafCount r ≤ H i :=
  let ⟨H,bound,size⟩ := freeTowerPlane_small origin
  ⟨H,bound,size⟩

private theorem leafCount_planeCast {o p : SmoothTowerOrigin} (h : o = p)
    (r : GeneralPlaneRequest (weakTowerDegree o)) :
    leafCount (cast (congrArg (fun o => GeneralPlaneRequest (weakTowerDegree o)) h) r) = leafCount r := by
  cases h
  rfl

private theorem freePlane_cast {o p : SmoothTowerOrigin} (h : o = p)
    {r : GeneralPlaneRequest (weakTowerDegree o)} (free : IsFreeTowerPlane o r) :
    IsFreeTowerPlane p (cast (congrArg (fun o => GeneralPlaneRequest (weakTowerDegree o)) h) r) := by
  cases h
  exact free

set_option maxHeartbeats 800000 in
theorem weakTowerChild_bound {o : SmoothTowerOrigin} {X j : ℕ} {q : WeakTowerQuery (j+1)}
    {p : WeakTowerQuery j}
    (free : ∀ r, IsFreeTowerPlane o r → leafCount r ≤ X)
    (source : q.1.1 = o) (size : leafCount q.1.2.2 ≤ X)
    (allowed : ∃ eq : p.1.1 = q.1.1,
      WeakPlaneChild q.1.1.conductor (gainLastIndex q.1.1.conductor.totient weakGainExponent)
        (weakInstanceQuality q.1.1 j) (q.1.1.multiplication (weakTowerStage q.1.1))
        (q.1.1.unit (weakTowerStage q.1.1)) q.1.2.2
        (cast (congrArg (fun o => GeneralPlaneRequest (weakTowerDegree o)) eq) p.1.2.2)) :
    p.1.1 = o ∧ leafCount p.1.2.2 ≤ X := by
  obtain ⟨eq,child⟩ := allowed
  let encoded := cast (congrArg (fun o => GeneralPlaneRequest (weakTowerDegree o)) eq) p.1.2.2
  change WeakPlaneChild _ _ _ _ _ _ encoded at child
  have small : leafCount encoded ≤ X := by
    rcases child with same | ⟨w,h,e⟩
    · rw [same]
      exact size
    · have depth := q.2.1.1
      rw [q.2.2] at depth
      have hfree : IsFreeTowerPlane q.1.1 encoded := ⟨j, Nat.le_of_succ_le depth, w, h, e⟩
      exact (leafCount_planeCast source encoded) ▸ free _ (freePlane_cast source hfree)
  exact ⟨eq.trans source,(leafCount_planeCast eq _) ▸ small⟩
set_option maxHeartbeats 1400000 in
theorem weakTower_fixedOriginThrifty (cs : ℕ) (R : BinaryTree)
    (o : SmoothTowerOrigin) (Z X : ℕ)
    (free : ∀ r, IsFreeTowerPlane o r → leafCount r ≤ X)
    (base : ∀ q : WeakTowerQuery 0, q.1.1 = o → leafCount q.1.2.2 ≤ X →
      Thrifty (baseAns cs) R (InterfaceCode.q (S := weakTowerSig 0) q) (weakTowerBase q) Z)
    (step : ∀ j (q : WeakTowerQuery (j+1)), q.1.1 = o → leafCount q.1.2.2 ≤ X →
      ThriftyOutside (baseAns cs) (weakTowerCorrect j) R R (InterfaceCode.q (S := weakTowerSig (j+1)) q)
        (weakTowerBody j q) Z) :
    ∀ j (q : WeakTowerQuery j), q.1.1 = o → leafCount q.1.2.2 ≤ X →
      Thrifty (baseAns cs) R (InterfaceCode.q (S := weakTowerSig j) q) (weakTowerProgram.run j q) ((j+1)*Z) := by
  intro j
  induction j with
  | zero =>
    intro q source size
    rw [Nat.zero_add,one_mul]
    exact base q source size
  | succ j ih =>
    intro q source size
    have allowed := weakTowerSubstitution_child cs j q
    have merged := step j q source size (weakTowerProgram.run j) ((j+1)*Z) fun p asked => by
      obtain ⟨same,small⟩ := weakTowerChild_bound free source size (allowed (.inr p) asked)
      exact ⟨weakTowerRun_sure cs j p,ih p same small⟩
    simpa only [TowerProgram.run,weakTowerProgram,Nat.succ_mul] using merged

end SubexponentialFiltration
