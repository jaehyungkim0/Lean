import PrimeFiltration.TableApproximationAssembly
import PrimeFiltration.PeriodModificationPacketGroupsCost
import QL.Run.Short.Lists

namespace PrimeFiltration

open QL QL.P01 QL.Approx OneField Matrix Module NumberField

set_option maxHeartbeats 3000000 in
/-- The modification loop and exact postprocessing preserve feasibility
of the approximation calls on the computed written lattices. -/
theorem tableWithApproximation_feas {Γ : Ctx} [Pace] [Space]
    {p n δ : Γ.ι → ℕ} [∀ i, Fact (p i).Prime] [∀ i, NeZero (p i)]
    {F : Γ.ι → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)] [∀ i, IsTotallyReal (F i)]
    {θ : ∀ i, Basis (Fin (n i)) ℚ (F i)}
    {B : ∀ i, Basis (Fin (n i)) ℤ (𝓞 (F i))}
    {q : ∀ i, Ideal (𝓞 (F i))} [∀ i, (q i).IsMaximal]
    {U : ∀ i, LatData (F i) (Fin (δ i))} {x : ∀ i, WrittenLattice (n i) (δ i)}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {one : ∀ i, Fin (n i) → ℚ} {Q : ∀ i, Submodule ℤ (Fin (δ i) → Fin (n i) → ℚ)}
    {I : Γ.ι → Interface} [∀ i, InterfaceCode (I i)]
    (ans : ∀ i, AllowedAnswers (I i)) (ok : ∀ i, (I i).Query → Prop)
    (approx : ∀ i, WrittenLattice (n i) (δ i) →
      Alg (I i) (List (Submodule ℤ (Fin (δ i) → Fin (n i) → ℚ))))
    (hB : ∀ i j, (B i j : F i) = θ i j) (unit_eq : ∀ i, (θ i).equivFun.symm (one i) = 1)
    (hpq : ∀ i, (p i : 𝓞 (F i)) ∈ q i) (residue : ∀ i, (𝓞 (F i) ⧸ q i) ≃+* ZMod (p i))
    (kernel : ∀ i, (Q i).map (periodReadTableau (θ i) (Equiv.refl (Fin (δ i)))) =
      (q i • (U i).lat.carrierModule).restrictScalars ℤ)
    (correct : ∀ i, IsMultiplicationTable (θ i) (T i))
    (enc : ∀ i, IsEncodingOf (θ i) (x i) (U i).lat)
    (hp : PolyU Γ p) (hn : PolyU Γ n) (hδ : PolyU Γ δ)
    (room : PBd Γ fun i => p i^(δ i*δ i))
    (hOne : Poly Γ one) (hQ : Poly Γ Q) (fgQ : ∀ i, (Q i).FG) (hT : Poly Γ T) (hx : Poly Γ x)
    (cert : ∀ i (V : LatData (F i) (Fin (δ i))) (v : WrittenLattice (n i) (δ i)),
      IsEncodingOf (θ i) v V.lat →
      (approx i v).Abides (ans i) (ok i) (fun raw =>
        ∃ W : List (WrittenSaturated (θ i) V.lat), W.map Subtype.val = raw ∧
          let C := chainOf WrittenSaturated.read W
          ⊥ ∈ C ∧ ⊤ ∈ C ∧ ∀ g ≤ δ i,
            V.lat.polygon g ≤ V.lat.polygonOf C g + 3/16 * periodExactTolerance (n i))) :
    let lists i := periodModificationMatrices (p i) (δ i)
    let D := Γ.ext (fun i => Matrix (Fin (δ i)) (Fin (δ i)) (ZMod (p i))) fun i M => M ∈ lists i
    Feas D (fun u => ans u.1) (fun u =>
      let R := tableModificationRecode (T u.1) (one u.1) (x u.1).2
        (tableWrittenModification (Q u.1) (T u.1) (x u.1) u.2.1)
      approx u.1 R.2) →
    Feas Γ ans (fun i => tableWithApproximation (p := p i) (T i)
      (one i) (Q i) (x i) (approx i)) := by
  intro lists D feasible
  let R (u : D.ι) := tableModificationRecode (T u.1) (one u.1) (x u.1).2
    (tableWrittenModification (Q u.1) (T u.1) (x u.1) u.2.1)
  have recode : Poly D R :=
    tableModificationRecode_from_input_poly (Γ := D) (q := fun u => q u.1)
      (fun u => B u.1) (fun u => hB u.1) (fun u => hpq u.1)
      (fun u => correct u.1) (fun u => enc u.1) (fun u => kernel u.1)
      hn.weaken hδ.weaken hOne.weaken hQ.weaken (fun u => fgQ u.1)
      hT.weaken hx.weaken Poly.var
  let run (u : D.ι) := approx u.1 (R u).2
  let E := D.ext (fun u => List (Submodule ℤ (Fin (δ u.1) → Fin (n u.1) → ℚ)))
    fun u chain => (run u).Out (ans u.1) chain
  have after : Poly E (fun u => ((R u.1).1, u.2.1)) :=
    recode.fst.weaken.mk Poly.var
  have paired : Feas D (fun u => ans u.1)
      (fun u => (run u).bind fun chain => Alg.step [] ((R u).1, chain)) :=
    feasible.bind (Feas.step [] after)
  have batch : Feas Γ ans (fun i => tableApproximationPackets (p := p i)
      (T i) (one i) (Q i) (x i) (approx i)) :=
    Feas.mapA (periodModificationMatrices_poly hp hδ room) paired
  let X := Γ.ext (fun i => List (WrittenModificationPacket (n i) (δ i))) fun i packets =>
    (tableApproximationPackets (p := p i) (T i) (one i) (Q i)
      (x i) (approx i)).Out (ans i) packets
  let packets (u : X.ι) := u.2.1
  have good (u : X.ι) :=
    (tableApproximationPackets_abides (q u.1) (hpq u.1) (residue u.1) (B u.1) (hB u.1)
      (one u.1) (unit_eq u.1) (correct u.1) (U u.1) (x u.1) (enc u.1) (Q u.1) (kernel u.1)
      (ans u.1) (ok u.1) (approx u.1) (cert u.1)).sure (packets u) u.2.2
  have card (i : Γ.ι) : Nat.card (𝓞 (F i) ⧸ q i) = p i :=
    (Nat.card_congr (residue i).toEquiv).trans (Nat.card_eq_fintype_card.trans (ZMod.card (p i)))
  have admissible (u : X.ι) :=
    (tableModificationPackets_spec (q u.1) (hpq u.1) (card u.1) (B u.1) (hB u.1)
      (correct u.1) (U u.1).lat (x u.1) (enc u.1) (packets u) (good u).1 (good u).2).1
  have fg (u : X.ι) (packet : WrittenModificationPacket (n u.1) (δ u.1))
      (mem : packet ∈ packets u) (Y) (hY : Y ∈ packet.2) : Y.FG := by
    obtain ⟨S,hB,W,e,_⟩ := (good u).1 packet mem
    obtain ⟨Z,_,rfl⟩ := List.mem_map.mp (e.symm ▸ hY)
    exact (Submodule.fg_map_iff _ (periodReadTableau_injective (θ u.1) (Equiv.refl _))).mp
      ((WrittenSaturated.map_read Z).symm ▸
        (WrittenSaturated.read Z).asLattice.finitelyGenerated.restrictScalars)
  have groups := periodModificationPacketGroups_poly (Γ := X) hn.weaken hδ.weaken hp.toPoly.weaken
    hT.weaken hx.weaken (show Poly X packets from Poly.var) fg
  have done := writtenPeriodFiltrationRaw_poly (Γ := X) (θ := fun u => θ u.1)
    (U := fun u => (U u.1).lat) hn.weaken hδ.weaken hT.weaken hx.weaken groups admissible
  exact batch.bind (Feas.step [] done)

end PrimeFiltration
