import PrimeFiltration.SmoothTotientSchedulerDeterminantTable
import PrimeFiltration.PrimePowerSchedulerInitial
import PrimeFiltration.PeriodSchedulerInitializationCost

namespace PrimeFiltration

open QL QL.P01 QL.Shape QL.Approx QL.Boot Matrix Module NumberField RankOne OneField

theorem tableInitialTable_poly {Γ : Ctx} {n δ D : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ} {one : ∀ i, Fin (n i) → ℚ} {x : ∀ i, WrittenLattice (n i) (δ i)}
    (hn : PolyU Γ n) (hδ : PolyU Γ δ) (hD : PolyU Γ D) (space : Roomy Γ δ D)
    (hT : Poly Γ T) (ho : Poly Γ one) (hx : Poly Γ x) :
    Poly Γ fun i => (tableInitialTable (D := D i) (T i) (one i) (x i)) :=
  Poly.lam (PolyEnum.tab hδ hD space)
    (tableInitialWeylMajorant_poly hn.weaken hδ.weaken (space.index hδ hD) hT.weaken ho.weaken hx.weaken)

set_option maxHeartbeats 2000000 in
theorem smoothDeterminantTable_poly {Γ : Ctx} {n δ D : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ} {one : ∀ i, Fin (n i) → ℚ} {x : ∀ i, WrittenLattice (n i) (δ i)}
    {entries : ∀ i, List ((Fin (n i) → ℚ) × ℚ)}
    (hn : PolyU Γ n) (hδ : PolyU Γ δ) (hD : PolyU Γ D) (space : Roomy Γ δ D)
    (hT : Poly Γ T) (ho : Poly Γ one) (hx : Poly Γ x) (he : Poly Γ entries) :
    Poly Γ fun i => smoothDeterminantTable (D := D i) (T i) (one i) (x i) (entries i) := by
  classical
  let Δ := Γ.all fun i => upTo (δ i) (D i)
  let ν (j : Δ.ι) := j.2.1.1
  let k (j : Δ.ι) := (ν j).cols
  let frame := space.index hδ hD
  let en : PolyEnum Δ (fun u => Fin (n u.1)) := PolyEnum.fin hn.weaken
  let er := PolyEnum.fin frame.enum.enumCard
  have hk : PolyU Δ k := PolyU.of_bd frame.shape.shape_cols
    (hD.bd.weaken.of_le fun j => mem_upTo.1 j.2.1.2)
  have test := (hk.toPoly.shape_smul (Poly.shape_ω hδ.weaken hδ.toPoly.weaken)).eq frame.shape
  have zeroVec : Poly Δ fun j => (0 : Fin (n j.1) → ℚ) :=
    Poly.fun_const en (Poly.const (0 : ℚ))
  have entry := he.weaken.list_getD (hk.toPoly.nat_sub (Poly.const 1))
    (zeroVec.mk (Poly.const (0 : ℚ)))
  have det := writtenDeterminantUniform_poly hn hδ hT hx
  have metric : Poly Γ fun i => (writtenDeterminantUniform (T i) (x i)).2 0 0 :=
    (det.snd.app (Poly.const (0 : Fin 1))).app (Poly.const (0 : Fin 1))
  have b := tablePowerMajorizedTriple_poly hn.weaken hk hT.weaken ho.weaken metric.weaken entry
  have write {y : ∀ j : Δ.ι, Fin (n j.1) → ℚ} (hy : Poly Δ y) :
      Poly Δ fun j => fun (_ _ : Fin (writtenShapeRank (ν j))) => y j :=
    Poly.fun_const er (Poly.fun_const er hy)
  have result := Poly.ite' test ( (write b.fst).mk ((write b.snd.fst).mk b.snd.snd))
    ((write zeroVec).mk ((write zeroVec).mk (Poly.const (0 : ℚ))))
  apply Poly.lam (PolyEnum.tab hδ hD space)
  apply result.congr
  intro j
  unfold smoothDeterminantTable
  have castConstant {a b : Shape (δ j.1)} (h : a = b)
      (t : (Fin (n j.1) → ℚ) × (Fin (n j.1) → ℚ) × ℚ) :
      cast (congrArg (fun sh => WrittenNormalizedMajorant (n j.1) (writtenShapeRank sh)) h)
        (fun _ _ => t.1, fun _ _ => t.2.1, t.2.2) =
        (fun _ _ => t.1, fun _ _ => t.2.1, t.2.2) := by subst b; rfl
  dsimp only [k,ν]
  by_cases h : j.2.1.1.cols • ω (δ j.1) (δ j.1) = j.2.1.1
  · rw [ite_eq_left h, dite_eq_left h, tableSchedulerDeterminantEntry, castConstant, List.getD_eq_getElem?_getD]
    exact h
  · rw [ite_eq_right h, dite_eq_right h]
    rfl

end PrimeFiltration
