import SubexponentialFiltration.WeakTowerSampling

namespace SubexponentialFiltration

open QL QL.P01 PrimeFiltration OneField
open scoped ENNReal

private theorem weakTowerBaseCtx_data : Poly weakTowerBaseCtx (fun q => q.1) :=
  ⟨.inp, PBd.sz.of_le (fun _ => Nat.le_add_right _ _)⟩

private theorem weakTowerBaseCtx_block :
    PBd weakTowerBaseCtx (fun q => 2^(weakInstanceBlock q.1.1+1)) :=
  PBd.sz.of_le (fun q => by
    change _ ≤ weakTowerLength 0 q + if (0 : ℕ) = 0 then _ else _
    simp)

theorem weakTowerRun_records (cs : ℕ) :
    ∃ᵈ e : ℕ, ∀ (o : SmoothTowerOrigin) (X : ℕ),
      (∀ r, IsFreeTowerPlane o r → leafCount r ≤ X) →
      ∀ j (q : WeakTowerQuery j), q.1.1 = o → leafCount q.1.2.2 ≤ X →
      (weakTowerProgram.run j q).Notes (baseAns cs)
        (fun v => leafCount v ≤ (weakTowerLocalCeiling o X)^e) := by
  have data₁ : Poly weakTowerNodeBits (fun p => p.2.1) := Poly.given
  obtain ⟨R₀,b₀,notes₀⟩ := (weakTowerBase_resources cs weakTowerBaseCtx_data weakTowerBaseCtx_block).records
  obtain ⟨R₁,b₁,notes₁⟩ := (weakTowerBody_feas cs data₁).records
  obtain ⟨e₀,_,range₀⟩ := b₀.exists_le_base 0
  obtain ⟨e₁,_,range₁⟩ := b₁.exists_le_base 0
  refine ⟨max e₀ e₁,?_⟩
  intro o X free
  let cap := weakTowerLocalCeiling o X
  have room : 3 ≤ cap := Nat.le_add_left _ _
  have pos : 0 < cap := by omega
  refine weakTower_closedNotes cs o X free _ ?_ ?_
  · intro q source size v noted
    have lt : weakTowerBaseCtx.sz q < cap := by
      change weakTowerWork 0 q < cap
      have h := weakTowerLength_le o q source size
      simp only [weakTowerWork,ite_true]
      rw [source]
      dsimp only [cap,weakTowerLocalCeiling]
      omega
    exact (notes₀ q v noted).trans ((range₀ q cap room (by simpa using lt)).trans
      (Nat.pow_le_pow_right pos (le_max_left e₀ e₁)))
  · intro j q source size v noted
    have lt : weakTowerNodeBits.sz ⟨j,q⟩ < cap :=
      (weakTowerLength_le o q source size).trans_lt ((Nat.lt_add_of_pos_right (by decide : 0 < 3)).trans_le
        (Nat.add_le_add_right (Nat.le_add_right _ _) 3))
    exact (notes₁ ⟨j,q⟩ v noted).trans ((range₁ ⟨j,q⟩ cap room (by simpa using lt)).trans
      (Nat.pow_le_pow_right pos (le_max_right e₀ e₁)))

noncomputable def weakTowerEventBound (o : SmoothTowerOrigin) (j : ℕ) : ℕ :=
  (3*splitProductEvents (weakTowerDegree o) o.conductor 6+2)*
    (2*planeBodyEvents (weakTowerDegree o) o.conductor (gainLastIndex o.conductor.totient weakGainExponent)+2)^j

set_option maxHeartbeats 2500000 in
theorem weakTowerRun_brisk {Γ : Ctx} {j : Γ.ι → ℕ} {q : ∀ i, WeakTowerQuery (j i)}
    (cs : ℕ) (data : Poly Γ (fun i => (q i).1))
    (block : PBd Γ (fun i => 2^(weakInstanceBlock (q i).1.1+1)))
    (budget : PBd Γ (fun i => weakTowerEventBound (q i).1.1 (j i))) :
    Brisk Γ (fun _ => baseAns cs) (fun i => weakTowerProgram.run (j i) (q i)) := by
  let o i := (q i).1.1
  let s i := weakTowerStage (o i)
  have origin : Poly Γ o := data.sigma_fst
  obtain ⟨hm,_,hn,_,hT,ho⟩ := weakTowerOrigin_fields_poly origin
  have hN := Poly.un_totient hm
  have hk := chooseBlock_polyU hN
  have depth := weakQualityDepth_polyU weakGainExponent hN.toPoly hn hm.toPoly hk.toPoly
  have level : PolyU Γ j :=
    (PolyU.of_le data.sigma_snd.fst depth (fun i => (q i).2.1.1)).congr
      (fun i => congrArg UnaryNumber.mk (q i).2.2)
  have hA := weakQuality_poly hN.toPoly hn hm.toPoly hk.toPoly level
  obtain ⟨H,hH,hr⟩ := weakTowerFreeSize origin
  let X i := max (H i) (leafCount (q i).1.2.2)
  have x : PBd Γ X := hH.max data.sigma_snd.snd.leafCount
  have free i : ∀ r, IsFreeTowerPlane (o i) r → leafCount r ≤ X i :=
    fun r h => (hr i r h).trans (le_max_left ..)
  have parent i : leafCount (q i).1.2.2 ≤ X i := le_max_right .. 
  have cap : PBd Γ (fun i => weakTowerLocalCeiling (o i) (X i)) :=
    (((origin.leafCount.add (((PBd.const 2).mul depth.bd).add (.const 3))).add x).add block).add (.const 3)
  obtain ⟨R,e,sim⟩ := weakTowerHost_exists cs
  obtain ⟨a,asks⟩ := weakTowerRun_querySize cs
  obtain ⟨b,notes⟩ := weakTowerRun_records cs
  have work := level.un_succ.bd.mul (cap.pow e)
  have m := (((origin.leafCount.add (((PBd.const 2).mul depth.bd).add (.const 3))).add x).add (.const 3)).pow a
  have smaller := certifiedPlaneAnswers_small (fun i => (o i).basis_product (s i))
    (fun i => (o i).basis_unit (s i)) (fun i => (o i).basis (s i))
    (fun i => (o i).basis_value (s i)) (fun _ => Classical.choice inferInstance)
    hn hT ho data.sigma_snd.snd hA.rat_natCast
  let f : ∀ i, Alg SamplingAndCoins (Option (WrittenPlaneForm (weakTowerDegree (o i)))) :=
    fun i => weakTowerProgram.run (j i) (q i)
  have idea : Feas Γ (fun _ => baseAns cs) f := by
    obtain ⟨c,_,hc,compute⟩ := data.1
    have output := smaller.mono (fun i v out => weakTowerRun_sure cs (j i) (q i) v out)
    refine Feas.intro (c := c.before R) (hc.add ((PBd.const 8).add work)) (hc.add ((PBd.const 8).add work))
      (hc.add ((PBd.const 8).add work)) ?_ output m
      (fun i => asks (o i) (X i) (free i) (j i) (q i) rfl (parent i))
      ⟨_,cap.pow b,fun i => notes (o i) (X i) (free i) (j i) (q i) rfl (parent i)⟩
    intro i
    have h := (sim (o i) (X i) (free i) (j i) (q i) rfl (parent i)).via (compute i)
    exact QL.Tape.SimA.mono h (by omega) (by omega) (by omega)
  exact idea.brisk ⟨_,budget,fun i => (Alg.events_mono (fun _ _ _ => trivial)).trans (weakTowerRun_events (j i) (q i))⟩

end SubexponentialFiltration
