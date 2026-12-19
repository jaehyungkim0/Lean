import PrimeFiltration.PeriodWeylFormProductCost
import PrimeFiltration.PeriodTableauEnumeration

namespace PrimeFiltration.OneField

open QL QL.Shape QL.Weyl Matrix

set_option maxHeartbeats 1150000 in
theorem periodWeylValue_poly_enum {Γ : Ctx} {n δ : Γ.ι → ℕ}
    {a : ∀ i, WrittenWeylForm (n i) (δ i)}
    {G H : ∀ i, Matrix (Fin (δ i)) (Fin (δ i)) ℚ}
    (hn : PolyU Γ n) (enum : PolyEnum Γ fun i => SST (a i).1)
    (cols : PBd Γ fun i => (a i).1.cols)
    (ha : Poly Γ a) (hG : Poly Γ G) (hH : Poly Γ H) :
    Poly Γ fun i => writtenWeylValue (a i) (G i) (H i) := by
  let r i := writtenShapeRank (a i).1
  let en := PolyEnum.fin hn
  let er := PolyEnum.fin enum.enumCard
  let Δ := Γ.all fun i => Fin (r i)
  have index := periodEnumerationIndex_poly enum
  have left : Poly Δ fun q => ssVal (a q.1).1 (G q.1)
      ((Enumeration.equiv (SST (a q.1).1)) q.2.1) :=
    Poly.wordVal_of (Poly.const 1) hG.weaken index.val cols.weaken
  have right : Poly Δ fun q => ssVal (a q.1).1 (H q.1)
      ((Enumeration.equiv (SST (a q.1).1)) q.2.1) :=
    Poly.wordVal_of (Poly.const 1) hH.weaken index.val cols.weaken
  have hL : Poly Γ fun i j => ssVal (a i).1 (G i) ((Enumeration.equiv (SST (a i).1)) j) :=
    Poly.lam er left
  have hR : Poly Γ fun i j => ssVal (a i).1 (H i) ((Enumeration.equiv (SST (a i).1)) j) :=
    Poly.lam er right
  have hA : Poly Γ fun i => (a i).2 := ha.sigma_snd
  apply Poly.lam en
  simp only [writtenWeylValue, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  apply Poly.finset_sum (Poly.const (1 : ℚ)) ((Poly.finset_univ er).weaken)
  apply Poly.finset_sum (Poly.const (1 : ℚ)) ((Poly.finset_univ er).weaken.weaken)
  let Ω := ((Γ.all fun i => Fin (n i)).ext (fun q => Fin (r q.1)) fun _ j => j ∈ Finset.univ).ext
    (fun q => Fin (r q.1.1)) fun _ k => k ∈ Finset.univ
  have t : Poly Ω fun q => q.1.1.2.1 := Poly.var.weaken.weaken
  have j : Poly Ω fun q => q.1.2.1 := Poly.var.weaken
  have k : Poly Ω fun q => q.2.1 := Poly.var
  exact (((hL.weaken.weaken.weaken.app j).rat_mul (hR.weaken.weaken.weaken.app k)).rat_mul
    (((hA.weaken.weaken.weaken.app j).app k).app t))

set_option maxHeartbeats 1850000 in
/-- List products are evaluated directly, with one polynomial envelope
for all scalar products of the factors. -/
theorem periodWeylFormProduct_poly_flags {Γ : Ctx} {n δ : Γ.ι → ℕ} {ν : ∀ i, Shape (δ i)}
    {table : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {l : ∀ i, List (WrittenWeylForm (n i) (δ i))}
    (hn : PolyU Γ n) (hT : Poly Γ table) (frame : Flags Γ ν) (hl : Poly Γ l)
    (cols : ∀ i a, a ∈ l i → a.1.cols ≤ (ν i).cols) :
    Poly Γ fun i => writtenWeylFormProduct (table i) (ν i) (l i) := by
  let r i := writtenShapeRank (ν i)
  let er := PolyEnum.fin frame.enum.enumCard
  let en := PolyEnum.fin hn
  let e i := ⇑(Enumeration.equiv (SST (ν i)))
  let γ i a := Weyl.gam (ν i) ℚ (e i a)
  have index := periodEnumerationIndex_poly frame.enum
  let inv := Poly.submatrix (e := e) (e' := e) er er frame.flagged.inv.poly index index
  have hgam : Poly Γ γ := Poly.lam er (frame.flagged.γ.weaken.app index)
  unfold writtenWeylFormProduct
  dsimp only
  apply periodRationalPullback_poly en er er _ inv inv
  apply Poly.lam er
  apply Poly.lam er.weaken
  let Δ := (Γ.all fun i => Fin (r i)).all fun q => Fin (r q.1)
  let Ω := Δ.ext (fun q => WrittenWeylForm (n q.1.1) (δ q.1.1)) fun q b => b ∈ l q.1.1
  have a : Poly Δ fun q => q.1.2.1 := Poly.var.weaken
  have b : Poly Δ fun q => q.2.1 := Poly.var
  have fa : Poly Ω fun q => q.2.1 := Poly.var
  have bdCols : PBd Ω fun q => q.2.1.1.cols :=
    frame.bd_cols.weaken.weaken.weaken.of_le (fun q => cols q.1.1.1 q.2.1 q.2.2)
  have dim : PBd Ω fun q => dimV q.2.1.1 :=
    fa.sigma_snd.enum_of_fun.enumCard.bd.of_le fun q => by
      simp only [dimV_eq_card, writtenShapeRank]
      exact (Enumeration.card_eq (SST q.2.1.1)).ge.trans
        (by rw [Enumeration.card_fin])
  have child := periodTableauEnum fa.sigma_fst frame.rank.weaken.weaken.weaken bdCols
    frame.bd_two_pow.weaken.weaken.weaken dim
  have val := periodWeylValue_poly_enum hn.weaken.weaken.weaken child bdCols fa
    (hgam.weaken.weaken.app a).weaken (hgam.weaken.weaken.app b).weaken
  let lval : Poly Δ fun q => (l q.1.1).map
      (fun f => writtenWeylValue f (γ q.1.1 q.1.2.1) (γ q.1.1 q.2.1)) :=
    hl.weaken.weaken.list_map val
  exact periodProductList_poly hn.weaken.weaken hT.weaken.weaken lval

end PrimeFiltration.OneField
