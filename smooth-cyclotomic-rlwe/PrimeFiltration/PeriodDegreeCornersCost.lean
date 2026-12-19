/- Corner complexity argument adapted from Anthropic, PBC, QL.P01.Data.Check.Text.
   Released under the Apache 2.0 license. -/
import PrimeFiltration.PeriodDegreeCorners
import PrimeFiltration.PeriodDegreePointCost
import QL.P01.Data.Check.Text

namespace PrimeFiltration.OneField

open QL QL.P01

private theorem writtenIsCorner_poly {Γ : Ctx} {P : Γ.ι → List (ℕ × ℚ)} {w : Γ.ι → ℕ × ℚ} {n : Γ.ι → ℕ} (hP : Poly Γ P)
    (hw : Poly Γ w) (hn : PolyU Γ n) (le : ∀ i, ∀ x ∈ P i, x.1 ≤ n i) (le' : ∀ i, (w i).1 ≤ n i) :
    Poly Γ fun i => Test.IsCorner (P i) (w i) := by
  refine (hP.list_forall (by poly)).and' (hP.list_forall (hP.weaken.list_forall ?_))
  let Δ := (Γ.ext (fun _ => ℕ × ℚ) fun i x => x ∈ P i).ext (fun _ => ℕ × ℚ) fun p y => y ∈ P p.1
  have power {r : Δ.ι → ℚ} {a b : Δ.ι → ℕ} (hr : Poly Δ r) (ha : Poly Δ a) (hb : Poly Δ b)
      (small : ∀ p, a p ≤ n p.1.1) :
      Poly Δ fun p => r p ^ (a p - b p) :=
    hr.rat_pow (.of_le (ha.nat_sub hb) hn.weaken.weaken fun p => (Nat.sub_le ..).trans (small p))
  have left : Poly Δ fun p => p.1.2.1 := Poly.var.weaken
  have right : Poly Δ fun p => p.2.1 := .var
  have middle : Poly Δ fun p => w p.1.1 := hw.weaken.weaken
  exact (left.fst.nat_lt middle.fst).imp' ((middle.fst.nat_lt right.fst).imp'
    ((power middle.snd right.fst left.fst fun p => le _ _ p.2.2).rat_lt
      ((power left.snd right.fst middle.fst fun p => le _ _ p.2.2).rat_mul
        (power right.snd middle.fst left.fst fun _ => le' _))))

/-- All corner tests use rank differences bounded by the ambient integral dimension. -/
theorem writtenDegreeCorners_poly {Γ : Ctx} {n δ : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {H : ∀ i, WrittenCovariance (n := n i) (r := δ i)}
    {W : ∀ i, List (Submodule ℤ (Fin (δ i) → Fin (n i) → ℚ))}
    (hn : PolyU Γ n) (hδ : PolyU Γ δ) (hT : Poly Γ T) (hH : Poly Γ H) (hW : Poly Γ W) :
    Poly Γ fun i => writtenDegreeCorners (T i) (H i) (W i) := by
  classical
  let points i := (W i).map (writtenDegreePoint (T i) (H i))
  have hp : Poly Γ points := hW.list_map
    (writtenDegreePoint_poly hn.weaken hδ.weaken hT.weaken hH.weaken Poly.var)
  let Δ := Γ.ext (fun _ => ℕ × ℚ) fun i x => x ∈ points i
  let zero (i : Γ.ι) : Fin (δ i) → Fin (n i) → ℚ := 0
  have hz : Poly Γ zero := Poly.fun_const (PolyEnum.fin hδ)
    (Poly.fun_const (PolyEnum.fin hn) (Poly.const (0 : ℚ)))
  let N i := QCoord.dim (Fin (δ i) → Fin (n i) → ℚ)
  have rank : PolyU Γ N := by simpa only [Enumeration.card_eq, Fintype.card_fin, N] using (Poly.enum_dim hz).enumCard
  have small i (x) (hx : x ∈ points i) : x.1 ≤ N i := by
    obtain ⟨Y, _, rfl⟩ := List.mem_map.1 hx
    exact (Nat.div_le_self ..).trans (finrank_le_qdim Y)
  have v : Poly Δ fun i => i.2.1 := Poly.var
  exact hp.list_filter ((writtenIsCorner_poly hp.weaken v rank.weaken
    (fun i => small i.1) (fun i => small i.1 i.2.1 i.2.2)).decide)

end PrimeFiltration.OneField
