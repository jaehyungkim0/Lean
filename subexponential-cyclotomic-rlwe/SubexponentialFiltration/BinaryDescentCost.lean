import SubexponentialFiltration.BinaryStoredCost

namespace SubexponentialFiltration

open QL QL.P01 QL.Shape QL.Square QL.Maps PrimeFiltration OneField Matrix Module NumberField

set_option maxHeartbeats 2600000 in
theorem binaryDescentData_poly {Γ : Ctx} {n l : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ} {one : ∀ i, Fin (n i) → ℚ}
   
    {rows : ∀ i, BinaryRows (n i)} {dets : ∀ i, BinaryDets (n i)}
    (hn : PolyU Γ n) (hl : PolyU Γ l)
    (hT : Poly Γ T) (ho : Poly Γ one) (hr : Poly Γ rows) (hd : Poly Γ dets)
    : let ν i := l i • ω 2 1
      let product (i : Γ.ι) (a : Path (ν i) (ν i)) :=
        binaryDescendComponent (T i) (one i) (binaryRowRead (rows i)) (binaryDetRead (dets i)) a
      Poly Γ (fun i a => ((product i a).1,(product i a).2.1)) ∧
      Poly Γ (fun i a => (product i a).2.2) := by
  let ν i := l i • ω 2 1
  have hν : Poly Γ ν := hl.toPoly.shape_smul (Poly.shape_ω (Poly.un_const 2) (QL.Poly.const 1))
  let frame := binaryFlags hl.toPoly hl.bd 1
  let Δ := Γ.all fun i => Path (ν i) (ν i)
  have a : Poly Δ (fun i => i.2.1) := Poly.var
  have j : Poly Δ (fun i => (i.2.1.shape (1 : Fin 2))) :=
    (Poly.path_shape hν.weaken a).shape_row (QL.Poly.const (1 : Fin 2))
  have jBound : PBd Δ (fun i => (i.2.1.shape (1 : Fin 2))) :=
    hl.bd.weaken.of_le fun i => (binaryDescendShape i.2.1).1
  have r : Poly Δ (fun i => 2*(l i.1-(i.2.1.shape (1 : Fin 2)))) :=
    (QL.Poly.const 2).nat_mul (hl.toPoly.weaken.nat_sub j)
  have rBound : PBd Δ (fun i => 2*(l i.1-(i.2.1.shape (1 : Fin 2)))) :=
    ((PBd.const 2).mul hl.bd.weaken).of_le (fun _ => Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  have R := binaryRowRead_poly (Γ := Δ) hn.weaken r rBound hr.weaken
  have D := binaryDetRead_poly (Γ := Δ) hn.weaken j jBound hd.weaken
  let products (i : Γ.ι) (u : Path (ν i) (ν i)) :=
    binaryDescendComponent (T i) (one i) (binaryRowRead (rows i)) (binaryDetRead (dets i)) u
  have comp : Poly Δ (fun i => products i.1 i.2.1) :=
    binaryDescendComponent_poly (Γ := Δ) hn.weaken hl.toPoly.weaken hl.bd.weaken hT.weaken ho.weaken a R D
  let shapes : PolyEnum Γ (fun i => Path (ν i) (ν i)) := frame.path
  have parts : Poly Γ (fun i u => ((products i u).1,(products i u).2.1)) :=
    Poly.lam shapes (comp.fst.mk comp.snd.fst)
  have scales : Poly Γ (fun i u => (products i u).2.2) :=
    Poly.lam shapes comp.snd.snd
  exact ⟨parts,scales⟩

set_option maxHeartbeats 2600000 in
theorem binaryDescent_feas {Γ : Ctx} {p n l : Γ.ι → ℕ} (cs : ℕ)
    {F : Γ.ι → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)]
    {θ : ∀ i, Basis (Fin (n i)) ℚ (F i)}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ} {one : ∀ i, Fin (n i) → ℚ}
    {x : ∀ i, WrittenLattice (n i) 2} {U : ∀ i, LatData (F i) (Fin 2)}
    {rows : ∀ i, BinaryRows (n i)} {dets : ∀ i, BinaryDets (n i)}
    (table : ∀ i, IsMultiplicationTable (θ i) (T i)) (unit : ∀ i, (θ i).equivFun.symm (one i) = 1)
    (hp : Poly Γ p) (pos : ∀ i, 0 < p i) (hn : PolyU Γ n) (hl : PolyU Γ l)
    (hT : Poly Γ T) (ho : Poly Γ one) (hx : Poly Γ x) (hr : Poly Γ rows) (hd : Poly Γ dets)
    (spos : ∀ i (a : Path (l i • ω 2 1) (l i • ω 2 1)), 0 <
      (binaryDescendComponent (T i) (one i) (binaryRowRead (rows i)) (binaryDetRead (dets i)) a).2.2) :
    Feas Γ (fun _ => baseAns cs) fun i =>
      binaryDescent (p i) (l i) (T i) (one i) (x i) (binaryRowRead (rows i)) (binaryDetRead (dets i)) := by
  let ν i := l i • ω 2 1
  have hν : Poly Γ ν := hl.toPoly.shape_smul (Poly.shape_ω (Poly.un_const 2) (QL.Poly.const 1))
  let products (i : Γ.ι) (u : Path (ν i) (ν i)) :=
    binaryDescendComponent (T i) (one i) (binaryRowRead (rows i)) (binaryDetRead (dets i)) u
  obtain ⟨parts,scales⟩ := binaryDescentData_poly hn hl hT ho hr hd
  let pieces (i : Γ.ι) (a : Path (ν i) (ν i)) := ((products i a).1,(products i a).2.1)
  let scale (i : Γ.ι) (a : Path (ν i) (ν i)) := (products i a).2.2
  have fe := smoothSquare_feas (ν := ν) (p := p) (n := n) (δ := fun _ => 2)
    (Γ := Γ) (F := F) (θ := θ) (T := T) (one := one) (x := x) (G := pieces) (scale := scale)
    cs table unit U (show ∀ i a, 0 < scale i a from spos)
      hp pos hn (Poly.un_const 2) hν (binaryRoomDouble hl.bd) hT ho hx parts scales
  unfold binaryDescent
  dsimp only [ν,pieces,scale,products] at fe
  exact fe

end SubexponentialFiltration
