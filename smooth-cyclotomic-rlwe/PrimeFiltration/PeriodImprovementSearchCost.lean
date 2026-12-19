import PrimeFiltration.PeriodImprovementAdvanceCost
import PrimeFiltration.PeriodImprovementEquationSize
import PrimeFiltration.PeriodBoundedRankDescentCost

namespace PrimeFiltration.OneField

open QL QL.P01 QL.Shape QL.Square QL.Maps Matrix Module

variable {Γ : Ctx} {p Θ n δ g j : Γ.ι → ℕ}

private noncomputable abbrev width (δ g j : Γ.ι → ℕ) (i : Γ.ι) :=
  Enumeration.card (SST ((2*j i) • ω (δ i) (g i)))

set_option maxHeartbeats 2200000 in
/-- The whole bounded search has polynomial cost. All intermediate
canonical groups are computed by the same bounded family of intersections
of the original group with accumulated field equations. -/
theorem writtenImprovementSearch_feas (cs power : ℕ) [Part3.Apps] [Pow2Rule]
    (hg : ∀ i, g i ∈ Set.Ioo 0 (δ i)) {attempts : Γ.ι → ℕ} {cells : Γ.ι → List (List ℕ)}
    {x : ∀ i, WrittenLattice (n i) (δ i)} {a₀ s degree : Γ.ι → ℚ}
    {T q G : ∀ i, WrittenCovariance (n := n i) (r := width δ g j i)}
    {χ : ∀ i, Fin (width δ g j i) → Fin (n i) → ℚ}
    {X : ∀ i, WrittenImprovementState (n i) (width δ g j i)}
    (hN : PolyU Γ attempts) (hp : Poly Γ p) (hΘ : Poly Γ Θ) (hn : PolyU Γ n) (hδ : PolyU Γ δ)
    (hg' : Poly Γ g) (hj : PolyU Γ j) (roomBound : PBd Γ fun i => room (δ i) (2*(2*j i)))
    (hcells : Poly Γ cells) (hx : Poly Γ x) (ha₀ : Poly Γ a₀) (hs : Poly Γ s) (hdegree : Poly Γ degree)
    (hT : Poly Γ T) (hq : Poly Γ q) (hG : Poly Γ G) (hχ : Poly Γ χ) (hX : Poly Γ X)
    (fg : ∀ i, (X i).FG) :
    Feas Γ (fun i => (baseAns cs).add (writtenPlaneAnswers (n i) power)) fun i =>
      writtenImprovementSearch (hg := hg i) (attempts i) (p i) (Θ i) (cells i) (x i)
        (Enumeration.equiv (SST ((2*j i) • ω (δ i) (g i))))
        (Enumeration.equiv (SST (j i • ω (δ i) (g i))))
        (a₀ i) (s i) (degree i) (T i) (q i) (G i) (χ i) (X i) := by
  let R := width δ g j
  let Row i := Fin (R i) → Fin (n i) → ℚ
  let e i := Enumeration.equiv (SST ((2*j i) • ω (δ i) (g i)))
  let f i := Enumeration.equiv (SST (j i • ω (δ i) (g i)))
  let table i := periodMultiplicationTable (p i) (readPeriodCells (n i) (cells i))
  let draw i := writtenImprovementDraw (p i) (Θ i) (cells i) (x i) (e i) (f i) (s i) (q i) (G i) (χ i)
  let Sample i (S : WrittenImprovementSample (n i) (R i)) := (draw i).Out (baseAns cs) (some S)
  let Eqn i := writtenImprovementEquationPossible (table i) (χ i) (Θ i) power (Sample i)
  let Inv i (Y : WrittenImprovementState (n i) (R i)) :=
    ∃ l : List (Row i), Y = writtenImprovementCutHistory (table i) (X i) l ∧
      l.length + finrank ℤ Y ≤ R i*n i ∧ ∀ a ∈ l, Eqn i a
  have hm : PolyU Γ fun i => 2*j i := (Poly.un_const 2).un_mul hj
  have hr : PolyU Γ R := (Maps.Family.alpha (hg := hg) hδ hg' hm roomBound).base.enum.enumCard
  have ranks : PBd Γ fun i => R i*n i := (hr.un_mul hn).bd
  have rankUpper (i : Γ.ι) (Y : WrittenImprovementState (n i) (R i)) :
      finrank ℤ Y ≤ R i*n i := by
    refine (finrank_le_qdim Y).trans_eq ?_
    change Enumeration.card (Fin (R i)) * (Enumeration.card (Fin (n i))*1) = _
    simp
  have tbl : Poly Γ table := periodMultiplicationTable_poly hp (readPeriodCells_poly hn hcells)
  have drawTime := writtenImprovementDraw_feas cs hg hp hΘ hn hδ hg' hj
    (roomBound.of_le fun i => room_mono (δ i) (by omega)) hcells hx hs hq hG hχ
  have sampleSizes : Small Γ (fun i => WrittenImprovementSample (n i) (R i)) Sample :=
    drawTime.small.of_leafCount_le fun i S h => ⟨some S,h,by
      simp only [leafCount, enc_some, BinaryTree.size_cons, BinaryTree.size_nil]
      omega⟩
  have eqSizes := writtenImprovementEquation_small power hn hr tbl hχ hΘ sampleSizes
  let H := Γ.ext (fun i => List (Row i)) fun i l => l.length ≤ R i*n i ∧ ∀ a ∈ l, Eqn i a
  have histories : Small Γ (fun i => List (Row i))
      (fun i l => l.length ≤ R i*n i ∧ ∀ a ∈ l, Eqn i a) :=
    eqSizes.list ranks
  have group : Poly H fun i => writtenImprovementCutHistory (table i.1) (X i.1) i.2.1 :=
    writtenImprovementCutHistory_poly hn.weaken hr.weaken tbl.weaken hX.weaken (fun i => fg i.1) Poly.var
  have small : Small Γ (fun i => WrittenImprovementState (n i) (R i)) Inv :=
    (histories.image group).mono fun i Y ⟨l,eq,used,all⟩ => ⟨l,⟨by omega,all⟩,eq⟩
  let Δ := Γ.ext (fun i => WrittenImprovementState (n i) (R i)) Inv
  have stateFG (i : Δ.ι) : (i.2.1 : WrittenImprovementState (n i.1) (R i.1)).FG := by
    obtain ⟨_,eq,_,_⟩ := i.2.2
    rw [eq]
    exact (fg i.1).of_le inf_le_left
  have stepTime := writtenImprovementAdvanceTrial_feas (Γ := Δ) cs power (fun i => hg i.1)
    hp.weaken hΘ.weaken hn.weaken hδ.weaken hg'.weaken hj.weaken roomBound.weaken hcells.weaken hx.weaken
    ha₀.weaken hs.weaken hdegree.weaken hT.weaken hq.weaken hG.weaken hχ.weaken Poly.var stateFG
  unfold writtenImprovementSearch
  refine periodBoundedRankDescent_feas Inv (fun _ Y => finrank ℤ Y) hN hX stepTime
    small (ranks.of_le fun i => rankUpper i (X i)) ?_ ?_
  · intro i
    exact ⟨[],(writtenImprovementCutHistory_nil (table i) (X i)).symm,
      by simpa only [List.length_nil, zero_add] using rankUpper i (X i),by simp⟩
  · intro i Y Z inv out
    obtain ⟨less,S,z,fromDraw,reply,cut⟩ := writtenImprovementAdvanceTrial_next (p i) (Θ i)
      (cells i) (x i) (e i) (f i) (a₀ i) (s i) (degree i) (T i) (q i) (G i) (χ i)
      Y Z (baseAns cs) (writtenPlaneAnswers (n i) power) out
    obtain ⟨l,old,used,eligible⟩ := inv
    let equation := writtenImprovementEquation (table i) S.1 (χ i) z
    have eq : Z = writtenImprovementCutHistory (table i) (X i) (equation :: l) := by
      rw [cut,old,writtenImprovementCutHistory_cons]
    refine ⟨⟨equation :: l,eq,?_,List.forall_mem_cons.2 ⟨⟨S,fromDraw,z,reply,rfl⟩,eligible⟩⟩,less⟩
    calc
      (equation :: l).length + finrank ℤ Z = l.length + (finrank ℤ Z + 1) := by
        simp only [List.length_cons]
        omega
      _ ≤ l.length + finrank ℤ Y := Nat.add_le_add_left (Nat.succ_le_of_lt less) _
      _ ≤ R i*n i := used

end PrimeFiltration.OneField
