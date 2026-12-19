import PrimeFiltration.PeriodModificationRecodeCost

namespace PrimeFiltration.OneField

open QL QL.P01 Matrix Module NumberField

set_option maxHeartbeats 1800000 in
theorem periodModificationRecode_from_input_poly {Γ : Ctx} {p n δ : Γ.ι → ℕ}
    {K : Γ.ι → Type} [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    [∀ i, Fact (p i).Prime] [∀ i, IsCyclotomicExtension {p i} ℚ (K i)]
    {ζ : ∀ i, K i} {F : ∀ i, IntermediateField ℚ (K i)}
    {θ : ∀ i, Basis (Fin (n i)) ℚ (F i)} {A : ∀ i, Fin (n i) → Finset (ZMod (p i))}
    {U : ∀ i, LatData (F i) (Fin (δ i))} {x : ∀ i, WrittenLattice (n i) (δ i)}
    {M : ∀ i, Matrix (Fin (δ i)) (Fin (δ i)) (ZMod (p i))}
    (hodd : ∀ i, 2 < p i) (hz : ∀ i, IsPrimitiveRoot (ζ i) (p i))
    (pres : ∀ i, IsPeriodPresentation (ζ i) (F i) (θ i) (A i))
    (size : ∀ i a, (A i a).card = finrank (F i) (K i))
    (enc : ∀ i, IsEncodingOf (θ i) (x i) (U i).lat)
    (hp : PolyU Γ p) (hn : PolyU Γ n) (hδ : PolyU Γ δ)
    (hCells : Poly Γ fun i => writeCells (A i)) (hx : Poly Γ x) (hM : Poly Γ M) :
    Poly Γ fun i =>
      let T := periodMultiplicationTable (p i) (fun a => (A i a).image ZMod.val)
      periodModificationRecode T (x i).2 (writtenPeriodModification (fun a => (A i a).card) T (x i) (M i)) := by
  let en := PolyEnum.fin hn
  let cells i (a : Fin (n i)) := (A i a).image ZMod.val
  let counts i (a : Fin (n i)) := (A i a).card
  let T i := periodMultiplicationTable (p i) (cells i)
  let X i := writtenPeriodModification (counts i) (T i) (x i) (M i)
  let q i := periodResiduePrime (hodd i) (hz i) (F i)
  let read i := periodReadTableau (θ i) (Equiv.refl (Fin (δ i)))
  let basis i a := read i (writtenPeriodResidueBasis (p i) (counts i) (T i) (x i) a)
  let S i := periodRowSubspace (q i) (U i).lat.carrierModule (basis i) (M i)
  let Y i := Residue.preimage (q i) (U i).lat.carrierModule (S i)
  have hc : Poly Γ cells := (readPeriodCells_poly hn hCells).congr fun i => readPeriodCells_write (A i)
  have hT : Poly Γ T := periodMultiplicationTable_poly hp.toPoly hc
  have hcount : Poly Γ counts := Poly.lam en
    (((hc.weaken.app Poly.var).finset_card_nat).congr fun i =>
      Finset.card_image_of_injective _ (ZMod.val_injective (p i.1)))
  have hX : Poly Γ X := writtenPeriodModification_poly hp.toPoly hn hδ hcount hT hx hM
  have decode (i : Γ.ι) : (X i).map (read i) = (Y i).restrictScalars ℤ :=
    writtenPeriodModification_map (hodd i) (hz i) (pres i) (size i) (x i) (U i) (enc i) (M i)
  have fgY (i : Γ.ι) : (Y i).FG := (U i).lat.fg_of_le Residue.preimage_le
  have fgX (i : Γ.ι) : (X i).FG :=
    (Submodule.fg_map_iff (read i) (periodReadTableau_injective (θ i) (Equiv.refl _))).1
      ((decode i).symm ▸ (fgY i).restrictScalars)
  have inj (i : Γ.ι) (j : Fin (δ i)) :
      Function.Injective (periodIdealPairing (T i) (periodPrefixIdealRows (X i) j)) :=
    periodIdealPairing_injective (hz i) (pres i) (size i) _
      (periodModificationPrefixIdeal_ne_zero (hodd i) (hz i) (U i) (S i) j)
      (periodPrefixIdealRows_span (θ i) (decode i) (fgX i) (fgY i) j)
  exact periodModificationRecode_poly hn hδ hT hx.snd hX fgX inj

end PrimeFiltration.OneField
