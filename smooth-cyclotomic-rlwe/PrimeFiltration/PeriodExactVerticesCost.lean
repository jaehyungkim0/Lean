import PrimeFiltration.PeriodExactVertices
import PrimeFiltration.PeriodDegreeCornersCost

namespace PrimeFiltration.OneField

open QL QL.P01 Module NumberField

private theorem writtenSaturated_fg {n δ : ℕ} {F : Type} [Field F] [NumberField F]
    {θ : Basis (Fin n) ℚ F} {U : HermitianLattice F (Fin δ)} (Y : WrittenSaturated θ U) : Y.1.FG := by
  have inj : Function.Injective (periodReadTableau θ (Equiv.refl (Fin δ))) := by
    intro a b h
    funext j
    exact θ.equivFun.symm.injective (congrFun h j)
  have fg := finite_int_of_fg (U.fg_of_le Y.read.2.le)
  exact (Submodule.fg_map_iff _ inj).1 (Y.map_read.symm ▸ Module.Finite.iff_fg.mp fg)

noncomputable instance writtenSaturated_encInjective {n δ : ℕ} {F : Type} [Field F] [NumberField F]
    {θ : Basis (Fin n) ℚ F} {U : HermitianLattice F (Fin δ)} :
    Enc.Injective (WrittenSaturated θ U) :=
  ⟨fun {_ _} e => Subtype.ext ((enc_zsub_inj (writtenSaturated_fg _) (writtenSaturated_fg _)).1 e)⟩

theorem writtenSaturated_rank_poly {Γ : Ctx} {n δ : Γ.ι → ℕ}
    {F : Γ.ι → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)]
    {θ : ∀ i, Basis (Fin (n i)) ℚ (F i)}
    {U : ∀ i, HermitianLattice (F i) (Fin (δ i))}
    {Y : ∀ i, WrittenSaturated (θ i) (U i)} (hn : Poly Γ n) (hY : Poly Γ Y) :
    Poly Γ fun i => (Y i).rank := hY.val.un_zrank.toPoly.nat_div hn

set_option maxHeartbeats 1400000 in
theorem writtenExactVertices_poly {Γ : Ctx} {n δ : Γ.ι → ℕ}
    {F : Γ.ι → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)]
    {θ : ∀ i, Basis (Fin (n i)) ℚ (F i)}
    {U : ∀ i, HermitianLattice (F i) (Fin (δ i))}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {H : ∀ i, WrittenCovariance (n := n i) (r := δ i)}
    {W : ∀ i, List (WrittenSaturated (θ i) (U i))}
    (hn : PolyU Γ n) (hδ : PolyU Γ δ) (hT : Poly Γ T) (hH : Poly Γ H) (hW : Poly Γ W) :
    Poly Γ fun i => writtenExactVertices (T i) (H i) (W i) := by
  classical
  let S i := WrittenSaturated (θ i) (U i)
  let v i := writtenDegreeCorners (T i) (H i) ((W i).map Subtype.val)
  have hv : Poly Γ v := writtenDegreeCorners_poly hn hδ hT hH (hW.list_map Poly.var.val)
  let Δ := Γ.ext S fun i Y => Y ∈ W i
  have y : Poly Δ fun i => i.2.1 := Poly.var
  have p := writtenDegreePoint_poly hn.weaken hδ.weaken hT.weaken hH.weaken y.val
  let keep (i : Γ.ι) (Y : S i) := decide (writtenDegreePoint (T i) (H i) Y.1 ∈ v i)
  have kept : Poly Δ fun i => keep i.1 i.2.1 := (p.list_mem hv.weaken).decide
  have hTail := (hW.list_filter (q := keep) kept).list_dedup
  apply hTail.list_insertionSort
  exact (writtenSaturated_rank_poly hn.toPoly.weaken Poly.var.fst).nat_le
    (writtenSaturated_rank_poly hn.toPoly.weaken Poly.var.snd)

end PrimeFiltration.OneField
