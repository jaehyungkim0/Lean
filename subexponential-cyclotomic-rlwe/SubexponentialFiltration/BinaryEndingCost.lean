import SubexponentialFiltration.BinaryEnding
import SubexponentialFiltration.BinaryDescentCost

namespace SubexponentialFiltration

open QL QL.P01 QL.Shape QL.Square PrimeFiltration OneField Matrix Module NumberField

theorem binaryTerminalForm_poly {Γ : Ctx} {n : Γ.ι → ℕ}
    {raw : ∀ i, NormalizedRow (n i) (1 • ω 2 1)}
    (hn : PolyU Γ n) (hr : Poly Γ raw) :
    Poly Γ fun i => binaryTerminalForm (one_smul ℕ _) (raw i) := by
  have transport {ν κ : Shape 2} (e : ν = κ) {a : ∀ i, NormalizedRow (n i) ν}
      (ha : Poly Γ a) : Poly Γ fun i => (e ▸ a i : NormalizedRow (n i) κ) := by
    cases e
    exact ha
  have cast := transport (one_smul ℕ (ω 2 1)) hr
  exact finalPlaneForm_poly hn (Poly.un_const 2) (QL.Poly.const 2) hr.snd.snd
    (periodTowerTerminalForm_poly (Poly.un_const 2) (fun _ => by decide)
      ((binaryFlags (QL.Poly.const 1) (PBd.const 1) 1).enum) cast)

set_option maxHeartbeats 2600000 in
theorem binaryEnding_feas {Γ : Ctx} {p n : Γ.ι → ℕ} (cs : ℕ)
    {F : Γ.ι → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)] [∀ i, IsTotallyReal (F i)]
    {θ : ∀ i, Basis (Fin (n i)) ℚ (F i)}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ} {one : ∀ i, Fin (n i) → ℚ}
    {x : ∀ i, WrittenLattice (n i) 2} {U : ∀ i, LatData (F i) (Fin 2)}
    {rows : ∀ i, BinaryRows (n i)} {dets : ∀ i, BinaryDets (n i)}
    (table : ∀ i, IsMultiplicationTable (θ i) (T i)) (unit : ∀ i, (θ i).equivFun.symm (one i) = 1)
    (hp : Poly Γ p) (pos : ∀ i, 0 < p i) (hn : PolyU Γ n)
    (hT : Poly Γ T) (ho : Poly Γ one) (hx : Poly Γ x) (hr : Poly Γ rows) (hd : Poly Γ dets)
    (rowGood : ∀ i a, a ≤ 1 → ((U i).weylN ((2*(1-a)) • ω 2 1)).IsMajorized
      (decodeWeylMajorant (θ i) ⟨_,binaryRowRead (rows i) (2*(1-a))⟩).2)
    (detGood : ∀ i a, a ≤ 1 → ((U i).weylN (a • ω 2 2)).IsMajorized
      (decodeWeylMajorant (θ i) ⟨_,binaryDetRead (dets i) a⟩).2) :
    Feas Γ (fun _ => baseAns cs) fun i =>
      binaryEnding (p i) (T i) (one i) (x i) (binaryRowRead (rows i)) (binaryDetRead (dets i)) := by
  unfold binaryEnding
  have descent := binaryDescent_feas (U := U) cs table unit hp pos hn (Poly.un_const 1) hT ho hx hr hd
    (fun i a => by
      have ha := (binaryDescendShape a).1
      exact (binaryDescendComponent_spec (table i) (one i) (unit i) (U i)
        (binaryRowRead (rows i)) (binaryDetRead (dets i)) a (rowGood i _ ha) (detGood i _ ha)).1.s_pos)
  refine descent.bind ?_
  refine Feas.step [] ?_
  exact (Poly.var.option_map (binaryTerminalForm_poly hn.weaken.weaken Poly.var)).congr (fun _ => rfl)

end SubexponentialFiltration
