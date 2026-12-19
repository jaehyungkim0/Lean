import PrimeFiltration.PeriodModificationPackets

namespace PrimeFiltration.OneField

open QL QL.P01 Matrix Module NumberField

set_option maxHeartbeats 1500000 in
theorem periodModificationPacketGroups_poly {Γ : Ctx} {p n δ : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ} {x : ∀ i, WrittenLattice (n i) (δ i)}
    {packets : ∀ i, List (WrittenModificationPacket (n i) (δ i))}
    (hn : PolyU Γ n) (hδ : PolyU Γ δ) (hp : Poly Γ p) (hT : Poly Γ T) (hx : Poly Γ x)
    (hs : Poly Γ packets) (fg : ∀ i, ∀ packet ∈ packets i, ∀ W ∈ packet.2, W.FG) :
    Poly Γ fun i => periodModificationPacketGroups (p i) (T i) (x i) (packets i) := by
  let A := Γ.ext (fun i => WrittenModificationPacket (n i) (δ i)) fun i b => b ∈ packets i
  have packet : Poly A (fun u => u.2.1) := Poly.var
  let W (u : A.ι) := u.2.1.2
  let B := A.ext (fun u => Submodule ℤ (Fin (δ u.1) → Fin (n u.1) → ℚ)) fun u X => X ∈ W u
  have group : Poly B (fun v => v.2.1) := Poly.var
  have cuts : Poly B fun v => periodWrittenCandidate (p v.1.1) (T v.1.1) (v.1.2.1.1) (x v.1.1) v.2.1 :=
    periodWrittenCandidate_poly (Γ := B) hn.weaken.weaken hδ.weaken.weaken hp.weaken.weaken
      hT.weaken.weaken packet.fst.weaken hx.weaken.weaken group
      (fun v => fg v.1.1 v.1.2.1 v.1.2.2 v.2.1 v.2.2)
  have each : Poly A fun u => (W u).map (periodWrittenCandidate (p u.1) (T u.1) (u.2.1.1) (x u.1)) :=
    packet.snd.list_map cuts
  have tail := hs.list_flatMap
    (f := fun i packet => packet.2.map (periodWrittenCandidate (p i) (T i) packet.1 (x i))) each
  have zero : Poly Γ fun i => (0 : Fin (δ i) → Fin (n i) → ℚ) :=
    Poly.fun_const (PolyEnum.fin hδ) (Poly.fun_const (PolyEnum.fin hn) (Poly.const (0 : ℚ)))
  have hbot : Poly Γ fun i => (⊥ : Submodule ℤ (Fin (δ i) → Fin (n i) → ℚ)) := zero.zbot
  exact hbot.cons ((writtenLatticeCarrier_poly hn hδ hx).cons tail)

end PrimeFiltration.OneField
