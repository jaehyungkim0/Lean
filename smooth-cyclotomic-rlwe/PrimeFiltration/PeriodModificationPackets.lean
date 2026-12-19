import PrimeFiltration.PeriodExactRawOutput
import PrimeFiltration.PeriodModificationChain

namespace PrimeFiltration.OneField

open QL QL.P01 QL.Approx Matrix Module NumberField

abbrev WrittenModificationPacket (n δ : ℕ) :=
  Matrix (Fin δ) (Fin δ) (Fin n → ℚ) × List (Submodule ℤ (Fin δ → Fin n → ℚ))

/-- The initial endpoints and the written saturations of every returned
modification chain. -/
noncomputable def periodModificationPacketGroups {n δ : ℕ} (p : ℕ)
    (T : Fin n → Fin n → Fin n → ℚ) (x : WrittenLattice n δ)
    (packets : List (WrittenModificationPacket n δ)) : List (Submodule ℤ (Fin δ → Fin n → ℚ)) :=
  ⊥ :: writtenLatticeCarrier x ::
    packets.flatMap fun pair => pair.2.map (periodWrittenCandidate p T pair.1 x)

/-- The packet's written chain approximates the designated modification
in the coordinates of its written frame. -/
noncomputable def ModificationPacketFor {n δ : ℕ} {F : Type} [Field F] [NumberField F]
    [IsTotallyReal F] (θ : Basis (Fin n) ℚ F) (U : HermitianLattice F (Fin δ))
    (q : Ideal (𝓞 F)) (S : Submodule (𝓞 F ⧸ q) (U.Residue q))
    (packet : WrittenModificationPacket n δ) (ε : ℝ) : Prop :=
  ∃ hB : Function.Injective (packet.1.map θ.equivFun.symm).mulVec,
    let V := (U.modif q S).pull (packet.1.map θ.equivFun.symm) hB
    ∃ W : List (WrittenSaturated θ V), W.map Subtype.val = packet.2 ∧
      let C := chainOf WrittenSaturated.read W
      ⊥ ∈ C ∧ ⊤ ∈ C ∧ ∀ g ≤ δ, V.polygon g ≤ V.polygonOf C g + ε

variable {p n δ : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ F} {A : Fin n → Finset (ZMod p)} [IsTotallyReal F]

set_option maxHeartbeats 2500000 in
/-- An approximate packet for each residue subspace supplies all intrinsic
candidates, so exact rational postprocessing returns the public filtration. -/
theorem periodModificationPackets_spec (hp : 2 < p) (hz : IsPrimitiveRoot ζ p)
    (pres : IsPeriodPresentation ζ F θ A) (size : ∀ i, (A i).card = finrank F K)
    (U : HermitianLattice F (Fin δ)) (x : WrittenLattice n δ) (hx : IsEncodingOf θ x U)
    (packets : List (WrittenModificationPacket n δ)) :
    let q := periodResiduePrime hp hz F
    let T := periodMultiplicationTable p (fun j => (A j).image ZMod.val)
    let ε := (3 / 16 : ℝ) * periodExactTolerance n
    (∀ packet ∈ packets, ∃ S, ModificationPacketFor θ U q S packet ε) →
    (∀ S, ∃ packet ∈ packets, ModificationPacketFor θ U q S packet ε) →
    let groups := periodModificationPacketGroups p T x packets
    (∃ W : List (WrittenSaturated θ U), W.map Subtype.val = groups) ∧
      IsFiltrationOver θ x U (writtenPeriodFiltrationRaw T x groups) := by
  classical
  intro q T ε valid cover groups
  let : q.IsMaximal := periodResiduePrime_isMaximal hp hz F
  let cut (packet : WrittenModificationPacket n δ) :=
    packet.2.map (periodWrittenCandidate p T packet.1 x)
  have transfer (S) (packet) (ok : ModificationPacketFor θ U q S packet ε) :
      ∃ (C : Finset (U.modif q S).Saturated) (out : List (WrittenSaturated θ U)),
        (⊥ ∈ C ∧ ⊤ ∈ C ∧ ∀ g ≤ δ, (U.modif q S).polygon g ≤ (U.modif q S).polygonOf C g + ε) ∧
        out.map Subtype.val = cut packet ∧
        ∀ y ∈ C, U.saturationOf y.1 ∈ chainOf WrittenSaturated.read out := by
    obtain ⟨hB,W,hW,bot,top,poly⟩ := ok
    obtain ⟨C,out,cert,decode,contains⟩ :=
      periodModification_chain_transport hp hz pres size U x hx S packet.1 hB W ε bot top poly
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
  have terms (Y : U.Saturated) (term : U.degree.IsTerm Y) :
      Y ∈ chainOf WrittenSaturated.read W := by
    have epos : 0 ≤ ε := by unfold ε periodExactTolerance; positivity
    exact contains Y (HermitianLattice.IsTerm.isCandidate epos
      (periodExactTolerance_lt hp hz θ) precision term)
  exact ⟨⟨W,w⟩, w ▸ (writtenPeriodFiltrationRaw_eq T x W).symm ▸
    writtenPeriodFiltration_spec hz pres size x U hx W terms⟩

end PrimeFiltration.OneField
