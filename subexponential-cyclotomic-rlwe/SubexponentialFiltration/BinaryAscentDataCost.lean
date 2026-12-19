import SubexponentialFiltration.BinaryStoredCost
import PrimeFiltration.PeriodCalculusMapsCost

namespace SubexponentialFiltration

open QL QL.P01 QL.Shape QL.Square PrimeFiltration OneField Matrix Module NumberField

set_option maxHeartbeats 2500000 in
theorem binaryAscentData_poly {Γ : Ctx} {n j : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ} {one : ∀ i, Fin (n i) → ℚ}
    {rows : ∀ i, BinaryRows (n i)} {dets : ∀ i, BinaryDets (n i)}
    (hn : PolyU Γ n) (hj : PolyU Γ j) (pos : ∀ i, 1 ≤ j i)
    (hT : Poly Γ T) (ho : Poly Γ one) (hr : Poly Γ rows) (hd : Poly Γ dets) :
    let A (i : Γ.ι) := AlphaEven binaryInterior (2*j i)
    let top (i : Γ.ι) := binaryAscentTop (j i) (T i) (one i) (binaryRowRead (rows i))
    let pieces (i : Γ.ι) (a : A i) := binaryAscendComponent (T i) (one i)
      (binaryRowRead (rows i)) (binaryDetRead (dets i)) a.1
    Poly Γ top ∧ Poly Γ (fun i a => ((pieces i a).1,(pieces i a).2.1)) ∧
      Poly Γ (fun i a => (pieces i a).2.2) := by
  intro A top pieces
  let h2j := (Poly.un_const 2).un_mul hj
  let Δ := Γ.all A
  have t : Poly Γ top :=
    binaryAscentTop_poly hn hj pos hT ho
      (binaryRowRead_poly hn (QL.Poly.const 2) (PBd.const 2) hr)
      (binaryRowRead_poly hn (h2j.toPoly.nat_sub (QL.Poly.const 2))
        (h2j.bd.of_le (fun _ => Nat.sub_le _ _)) hr)
  have a : Poly Δ (fun i => i.2.1.1) := (Poly.var : Poly Δ (fun i => i.2.1)).val
  have sz := a.alpha_size
  have cap : PBd Δ (fun i => i.2.1.1.size) := h2j.bd.weaken.of_le fun i => binaryShape_size_le i.2.1.1
  have R := binaryRowRead_poly hn.weaken (h2j.toPoly.weaken.nat_sub sz)
    (h2j.bd.weaken.of_le (fun _ => Nat.sub_le _ _)) hr.weaken
  have D := binaryDetRead_poly hn.weaken sz cap hd.weaken
  have c : Poly Δ (fun i => pieces i.1 i.2.1) :=
    binaryAscendComponent_poly (Γ := Δ) hn.weaken h2j.toPoly.weaken h2j.bd.weaken hT.weaken ho.weaken a R D
  let enum : PolyEnum Γ A :=
    PolyEnum.alphaEven (hg := fun _ => binaryInterior) (Poly.un_const 2) (QL.Poly.const 1) h2j
      (by simpa only [cols_smul,cols_ω one_pos one_le_two,mul_one] using binaryRoomDouble h2j.bd)
  exact ⟨t,Poly.lam enum (c.fst.mk c.snd.fst),Poly.lam enum c.snd.snd⟩

end SubexponentialFiltration
