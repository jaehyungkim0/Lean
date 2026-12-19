import PrimeFiltration.SmoothTotientResidue
import PrimeFiltration.PeriodExactRawOutput
import PrimeFiltration.PeriodModificationPackets
import PrimeFiltration.PeriodModificationMatrices

namespace PrimeFiltration

open QL QL.P01 QL.Approx OneField Matrix Module NumberField

theorem periodBlockMatrix_mulVec_of_table {n r k : ℕ} {F : Type} [Field F] [NumberField F]
    {θ : Basis (Fin n) ℚ F} {T : Fin n → Fin n → Fin n → ℚ} (hT : IsMultiplicationTable θ T)
    (B : Matrix (Fin r) (Fin k) (Fin n → ℚ)) (y : Fin k × Fin n → ℚ) :
    readPeriodVector θ (periodBlockMatrix T B *ᵥ y) =
      B.map θ.equivFun.symm *ᵥ readPeriodVector θ y := by
  funext a
  have row : (fun b => (periodBlockMatrix T B *ᵥ y) (a,b)) =
      ∑ j, periodProduct T (B a j) (fun i => y (j,i)) := by
    funext b
    simp only [periodBlockMatrix, Matrix.of_apply, mulVec, dotProduct, Fintype.sum_prod_type,
      periodProduct, Finset.sum_apply]
  change θ.equivFun.symm (fun b => (periodBlockMatrix T B *ᵥ y) (a,b)) = _
  rw [row, map_sum]
  simp only [Matrix.map_apply, mulVec, dotProduct, readPeriodVector]
  exact Finset.sum_congr rfl fun j _ => decode_periodProduct_of_table hT (B a j) (fun i => y (j,i))


theorem periodFrameMap_decode_of_table {n δ : ℕ} {F : Type} [Field F] [NumberField F]
    {θ : Basis (Fin n) ℚ F} {T : Fin n → Fin n → Fin n → ℚ} (hT : IsMultiplicationTable θ T)
    (B : Matrix (Fin δ) (Fin δ) (Fin n → ℚ)) (v : Fin δ → Fin n → ℚ) :
    let read := periodReadTableau θ (Equiv.refl (Fin δ))
    read (periodFrameMap T B v) = B.map θ.equivFun.symm *ᵥ read v := by
  exact periodBlockMatrix_mulVec_of_table hT B (fun j => v j.1 j.2)

variable {p n δ : ℕ} [hp : Fact p.Prime] {F : Type} [Field F] [NumberField F]
    [IsTotallyReal F] {θ : Basis (Fin n) ℚ F} {T : Fin n → Fin n → Fin n → ℚ}

set_option maxHeartbeats 2000000 in
theorem tableWrittenCandidate_map (q : Ideal (𝓞 F)) (hpq : (p : 𝓞 F) ∈ q)
    (hT : IsMultiplicationTable θ T)
    (U : HermitianLattice F (Fin δ)) (x : WrittenLattice n δ) (hx : IsEncodingOf θ x U)
    (S : Submodule (𝓞 F ⧸ q) (U.Residue (q)))
    (B : Matrix (Fin δ) (Fin δ) (Fin n → ℚ))
    (hB : Function.Injective (B.map θ.equivFun.symm).mulVec) :
    let read := periodReadTableau θ (Equiv.refl (Fin δ))
    ∃ e : Degree.Iso ((U.modif q S).pull (B.map θ.equivFun.symm) hB).degree (U.modif q S).degree,
      ∀ (W : WrittenSaturated θ ((U.modif q S).pull (B.map θ.equivFun.symm) hB)),
      (periodWrittenCandidate p T B x W.1).map read =
        (U.saturationOf (e W.read).1).1.restrictScalars ℤ := by
  intro read
  let N := U.modif q S
  let D := B.map θ.equivFun.symm
  obtain ⟨e,he⟩ := periodFrame_degreeIso N (B := D) hB
  refine ⟨e,?_⟩
  intro W
  let P := periodFrameMap T B
  have hP := periodFrameMap_decode_of_table hT B
  have image : (W.1.map P).map read = (e W.read).1.restrictScalars ℤ := by
    have comp : read.comp P = (D.mulVecLin.restrictScalars ℤ).comp read := by
      apply LinearMap.ext
      intro v
      exact hP v
    rw [← Submodule.map_comp, comp, Submodule.map_comp, W.map_read, he]
    rfl
  have mem {L : Submodule ℤ (Fin δ → Fin n → ℚ)} (v) :
      read v ∈ L.map read ↔ v ∈ L :=
    ⟨fun ⟨w,hw,eq⟩ => periodReadTableau_injective θ (Equiv.refl _) eq ▸ hw,
      fun hv => ⟨v,hv,rfl⟩⟩
  have original := writtenLatticeCarrier_map θ (Equiv.refl _) x U hx.2.1
  ext y : 1
  obtain ⟨v,rfl⟩ : ∃ v, read v = y :=
    ⟨fun i => θ.equivFun (y i), funext fun i => θ.equivFun.symm_apply_apply (y i)⟩
  rw [mem v]
  change v ∈ writtenLatticeCarrier x ∧ (p : ℤ) • v ∈ W.1.map P ↔
    read v ∈ (U.saturationOf (e W.read).1).1
  rw [periodModification_saturation_mem U p hp.out.ne_zero hpq (e W.read)]
  have eW : (p : 𝓞 F) • read v = read ((p : ℤ) • v) := by
    rw [map_zsmul, Nat.cast_smul_eq_nsmul (𝓞 F), Nat.cast_smul_eq_nsmul ℤ]
  rw [eW]
  have first : v ∈ writtenLatticeCarrier x ↔ read v ∈ U.carrierModule :=
    (mem v).symm.trans (SetLike.ext_iff.1 original (read v))
  have second : (p : ℤ) • v ∈ W.1.map P ↔ read ((p : ℤ) • v) ∈ (e W.read).1 :=
    (mem ((p : ℤ) • v)).symm.trans (SetLike.ext_iff.1 image (read ((p : ℤ) • v)))
  exact and_congr first second

set_option maxHeartbeats 2000000 in
/-- Transport an approximate chain through factored prime-power
modification coordinates and saturate each term in the original lattice. -/
theorem tableModification_chain_transport (q : Ideal (𝓞 F)) (hpq : (p : 𝓞 F) ∈ q)
    (hT : IsMultiplicationTable θ T)
    (U : HermitianLattice F (Fin δ)) (x : WrittenLattice n δ) (hx : IsEncodingOf θ x U)
    (S : Submodule (𝓞 F ⧸ q) (U.Residue (q)))
    (B : Matrix (Fin δ) (Fin δ) (Fin n → ℚ))
    (hB : Function.Injective (B.map θ.equivFun.symm).mulVec) :
    let N := U.modif q S
    let V := N.pull (B.map θ.equivFun.symm) hB
    ∀ (W : List (WrittenSaturated θ V)) (ε : ℝ),
      let chain := chainOf WrittenSaturated.read W
      ⊥ ∈ chain → ⊤ ∈ chain →
      (∀ g ≤ δ, V.polygon g ≤ V.polygonOf chain g + ε) →
      ∃ (C : Finset N.Saturated) (out : List (WrittenSaturated θ U)),
        (⊥ ∈ C ∧ ⊤ ∈ C ∧ ∀ g ≤ δ, N.polygon g ≤ N.polygonOf C g + ε) ∧
        out.map Subtype.val = W.map (fun Y => periodWrittenCandidate p T B x Y.1) ∧
        ∀ y ∈ C, U.saturationOf y.1 ∈ chainOf WrittenSaturated.read out := by
  classical
  intro N V W ε chain bot top polygon
  obtain ⟨e,decode⟩ := tableWrittenCandidate_map q hpq hT U x hx S B hB
  let out (Y : WrittenSaturated θ V) : WrittenSaturated θ U :=
    ⟨periodWrittenCandidate p T B x Y.1, U.saturationOf (e Y.read).1, decode Y⟩
  let C : Finset N.Saturated := chain.map e.toEmb.toEmbedding
  have reads (Y : WrittenSaturated θ V) : (out Y).read = U.saturationOf (e Y.read).1 :=
    (out Y).read_eq _ (decode Y)
  refine ⟨C,W.map out,⟨?_,?_,?_⟩,?_,?_⟩
  · exact e.map_bot ▸ Finset.mem_map_of_mem e.toEmb.toEmbedding bot
  · exact e.map_top ▸ Finset.mem_map_of_mem e.toEmb.toEmbedding top
  · intro g hg
    have bound := polygon g hg
    change V.degree.polygon g ≤ V.degree.polygonOf chain g + ε at bound
    rw [e.polygon_eq, e.polygonOf_eq] at bound
    exact bound
  · simp only [List.map_map]
    rfl
  · intro y hy
    obtain ⟨z,hz',rfl⟩ := Finset.mem_map.1 hy
    obtain ⟨Y,hY,rfl⟩ := mem_chainOf.1 hz'
    exact mem_chainOf.2 ⟨out Y,List.mem_map.2 ⟨Y,hY,rfl⟩,reads Y⟩

set_option maxHeartbeats 2500000 in
/-- An approximate packet for each residue subspace supplies all intrinsic
candidates, so exact rational postprocessing returns the public filtration. -/
theorem tableModificationPackets_spec (q : Ideal (𝓞 F)) [q.IsMaximal]
    (hpq : (p : 𝓞 F) ∈ q) (card : Nat.card (𝓞 F ⧸ q) = p)
    (basis : Basis (Fin n) ℤ (𝓞 F)) (basisEq : ∀ i, (basis i : F) = θ i) (hT : IsMultiplicationTable θ T)
    (U : HermitianLattice F (Fin δ)) (x : WrittenLattice n δ) (hx : IsEncodingOf θ x U)
    (packets : List (WrittenModificationPacket n δ)) :
    let ε := (3 / 16 : ℝ) * periodExactTolerance n
    (∀ packet ∈ packets, ∃ S, ModificationPacketFor θ U q S packet ε) →
    (∀ S, ∃ packet ∈ packets, ModificationPacketFor θ U q S packet ε) →
    let groups := periodModificationPacketGroups p T x packets
    (∃ W : List (WrittenSaturated θ U), W.map Subtype.val = groups) ∧
      IsFiltrationOver θ x U (writtenPeriodFiltrationRaw T x groups) := by
  classical
  intro ε valid cover groups
  let cut (packet : WrittenModificationPacket n δ) :=
    packet.2.map (periodWrittenCandidate p T packet.1 x)
  have transfer (S) (packet) (ok : ModificationPacketFor θ U q S packet ε) :
      ∃ (C : Finset (U.modif q S).Saturated) (out : List (WrittenSaturated θ U)),
        (⊥ ∈ C ∧ ⊤ ∈ C ∧ ∀ g ≤ δ, (U.modif q S).polygon g ≤ (U.modif q S).polygonOf C g + ε) ∧
        out.map Subtype.val = cut packet ∧
        ∀ y ∈ C, U.saturationOf y.1 ∈ chainOf WrittenSaturated.read out := by
    obtain ⟨hB,W,hW,bot,top,poly⟩ := ok
    obtain ⟨C,out,cert,decode,contains⟩ :=
      tableModification_chain_transport q hpq hT U x hx S packet.1 hB W ε bot top poly
    refine ⟨C,out,cert,decode.trans ?_,contains⟩
    change W.map (periodWrittenCandidate p T packet.1 x ∘ Subtype.val) = cut packet
    rw [← List.map_map, hW]
  have annotate (l : List (WrittenModificationPacket n δ))
      (good : ∀ packet ∈ l, ∃ S, ModificationPacketFor θ U q S packet ε) :
      ∃ L : List (WrittenSaturated θ U), L.map Subtype.val = l.flatMap cut := by
    induction l with
    | nil => exact ⟨[],rfl⟩
    | cons packet rest ih =>
      obtain ⟨S,ok⟩ := good packet List.mem_cons_self
      obtain ⟨_,l,_,same,_⟩ := transfer S packet ok
      obtain ⟨k,hk⟩ := ih (fun packet mem => good packet (List.mem_cons_of_mem _ mem))
      exact ⟨l ++ k, by simp [same,hk]⟩
  obtain ⟨l,hl⟩ := annotate packets valid
  let W := writtenSaturatedZero θ U :: writtenSaturatedWhole θ x U hx :: l
  have w : W.map Subtype.val = groups := by
    change ⊥ :: writtenLatticeCarrier x :: l.map Subtype.val = ⊥ :: writtenLatticeCarrier x :: packets.flatMap cut
    rw [hl]
  choose pick picked ok using cover
  choose C rows cCert cRows cMem using fun S => transfer S (pick S) (ok S)
  have precision (S) (bot : S ≠ ⊥) (top : S ≠ ⊤) :
      ⊥ ∈ C S ∧ ⊤ ∈ C S ∧ ∀ g ≤ U.rank,
        (U.modif q S).polygon g ≤ (U.modif q S).polygonOf (C S) g + ε :=
    ⟨(cCert S).1,(cCert S).2.1, fun g hg => (cCert S).2.2 g
      (hg.trans ((moduleRank_le_card U.carrierModule).trans_eq (Fintype.card_fin δ)))⟩
  have contains (Y : U.Saturated) (h : U.IsCandidate q C Y) :
      Y ∈ chainOf WrittenSaturated.read W := by
    rcases h with rfl | rfl | ⟨S,_,_,y,hy,rfl⟩
    · exact mem_chainOf.2 ⟨_,List.mem_cons_self,writtenSaturatedZero_read θ U⟩
    · exact mem_chainOf.2 ⟨_,List.mem_cons_of_mem _ List.mem_cons_self,writtenSaturatedWhole_read θ x U hx⟩
    · obtain ⟨Z,hZ,eq⟩ := mem_chainOf.1 (cMem S y hy)
      have hz : Z.1 ∈ groups := by
        refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨pick S,picked S,?_⟩))
        change Z.1 ∈ cut (pick S)
        rw [← cRows S]
        exact List.mem_map_of_mem hZ
      obtain ⟨z,hz,e⟩ := List.mem_map.1 (w ▸ hz : Z.1 ∈ W.map Subtype.val)
      exact mem_chainOf.2 ⟨z,hz,(congrArg WrittenSaturated.read (Subtype.ext e)).trans eq⟩
  refine ⟨⟨W,w⟩, ?_⟩
  rw [← w]
  rw [writtenPeriodFiltrationRaw_eq]
  apply writtenPeriodFiltration_spec_of_table hT (writtenPeriodDiscriminant_eq_of_table hT basis basisEq)
    x U hx W
  intro Y hY
  apply contains
  have dim : finrank ℚ F = n := by simpa using finrank_eq_card_basis θ
  apply residuePrime_isCandidate (p := p) q card U C _ Y hY
  simpa only [dim] using precision

end PrimeFiltration
