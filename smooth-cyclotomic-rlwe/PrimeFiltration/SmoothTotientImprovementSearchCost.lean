import PrimeFiltration.SmoothTotientImprovementAdvance
import PrimeFiltration.SmoothTotientImprovementTrialCost
import PrimeFiltration.PeriodImprovementSearchCost

namespace PrimeFiltration

open QL QL.P01 QL.Shape QL.Square QL.Maps Matrix Module OneField

section
variable {n r u δ g j : ℕ} [Part3.Apps] [Pow2Rule]

set_option maxHeartbeats 1500000 in
theorem smoothImprovementAdvanceTrial_next {hg : g ∈ Set.Ioo 0 δ} (p Θ : ℕ)
    (table : Fin n → Fin n → Fin n → ℚ) (one : Fin n → ℚ) (x : WrittenLattice n δ)
    (e : Fin r ≃ SST ((2*j) • ω δ g)) (f : Fin u ≃ SST (j • ω δ g))
    (a₀ s degree : ℚ) (T q G : WrittenCovariance (n := n) (r := r)) (χ : Fin r → Fin n → ℚ)
    (X Y : WrittenImprovementState n r)
    (ansG : AllowedAnswers SamplingAndCoins) (ansP : AllowedAnswers (writtenPlaneSig n))
    (pass : (smoothImprovementAdvanceTrial (hg := hg) p Θ table one x e f a₀ s degree T q G χ X).Out
      (ansG.add ansP) (some (.inl Y))) :
    finrank ℤ Y < finrank ℤ X ∧
      ∃ (S : WrittenImprovementSample n r) (z : Fin n → ℚ),
        (smoothImprovementDraw p Θ table one x e f s q G χ).Out ansG (some S) ∧
        ansP (writtenImprovementPlaneQuery Θ S.2.2) (.inr z) ∧
        Y = writtenImprovementCut table X S.1 χ z := by
  classical
  obtain ⟨raw, rawOut, post⟩ := smoothImprovementAdvanceTrial_out p Θ table one x e f
    a₀ s degree T q G χ X (ansG.add ansP) pass
  let Next := WrittenImprovementState n r ⊕ WrittenImprovementResult n r
  cases raw with
  | inl c =>
    change some (Sum.inr (.inl (tableImprovementNormalize (n*p) table T (s/(Θ : ℚ)^2) c)) : Next) =
      some (Sum.inl Y) at post
    have eq := Option.some.inj post
    cases eq
  | inr Z =>
    change (if n < finrank ℤ Z ∧ finrank ℤ Z < finrank ℤ X then some (Sum.inl Z : Next)
      else (tableImprovementEndpointTest (hg := hg) e table T Z degree).map
        (fun y => (Sum.inr (.inr y) : Next))) = some (Sum.inl Y) at post
    split at post
    · rename_i decreasing
      have eq := Sum.inl.inj (Option.some.inj post)
      subst Y
      refine ⟨decreasing.2, ?_⟩
      obtain ⟨S,draw,a,answered,result⟩ := smoothImprovementTrial_out p Θ table one x e f
        a₀ s q G χ X (ansG.add ansP) rawOut
      cases a with
      | inl H =>
        change (if tablePlaneFormAccept table one a₀ (writtenImprovementPlaneQuery Θ S.2.2) H then
          some (Sum.inl (writtenImprovementMajorant table Θ a₀ s q G χ S H) :
            WrittenImprovementTrialResult n r) else none) = some (Sum.inr Z) at result
        split at result
        · have he := Option.some.inj result
          cases he
        · contradiction
      | inr z =>
        change (if tablePlaneLineAccept table one (writtenImprovementPlaneQuery Θ S.2.2) z then
          some (Sum.inr (writtenImprovementCut table X S.1 χ z) :
            WrittenImprovementTrialResult n r) else none) = some (Sum.inr Z) at result
        split at result
        · exact ⟨S,z,draw,answered,(Sum.inr.inj (Option.some.inj result)).symm⟩
        · contradiction
    · obtain ⟨_,_,eq⟩ := Option.map_eq_some_iff.1 post
      cases eq

end

variable {Γ : Ctx} {p Θ n δ g j : Γ.ι → ℕ}

private noncomputable abbrev width (δ g j : Γ.ι → ℕ) (i : Γ.ι) :=
  Enumeration.card (SST ((2*j i) • ω (δ i) (g i)))

set_option maxHeartbeats 1800000 in
theorem smoothImprovementAdvance_poly {m : Γ.ι → ℕ} (hg : ∀ i, g i ∈ Set.Ioo 0 (δ i))
    {table : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ} {s degree : Γ.ι → ℚ}
    {T : ∀ i, WrittenCovariance (n := n i) (r := width δ g j i)}
    {X : ∀ i, WrittenImprovementState (n i) (width δ g j i)}
    {raw : ∀ i, WrittenImprovementTrialResult (n i) (width δ g j i)}
    (hm : Poly Γ m) (hΘ : Poly Γ Θ) (hn : PolyU Γ n) (hδ : PolyU Γ δ)
    (hg' : Poly Γ g) (hj : PolyU Γ j) (roomBound : PBd Γ fun i => room (δ i) (2*(2*j i)))
    (hTable : Poly Γ table) (hs : Poly Γ s) (hdegree : Poly Γ degree) (hT : Poly Γ T)
    (hX : Poly Γ X) (hraw : Poly Γ raw)
    (fg : ∀ i Y, raw i = Sum.inr Y → Y.FG) :
    Poly Γ fun i => smoothImprovementAdvance (hg := hg i) (m i) (Θ i) (table i)
      (Enumeration.equiv (SST ((2*j i) • ω (δ i) (g i)))) (T i) (s i) (degree i) (X i) (raw i) := by
  classical
  let R := width δ g j
  let Form i := WrittenNormalizedMajorant (n i) (R i)
  let Cut i := WrittenImprovementState (n i) (R i)
  let Out i := Option (Cut i ⊕ WrittenImprovementResult (n i) (R i))
  let e i := Enumeration.equiv (SST ((2*j i) • ω (δ i) (g i)))
  let s' i := s i/(Θ i : ℚ)^2
  let afterForm i (c : Form i) : Out i :=
    some (.inr (.inl (tableImprovementNormalize (m i) (table i) (T i) (s' i) c)))
  let afterCut i (Y : Cut i) : Out i :=
    if n i < finrank ℤ Y ∧ finrank ℤ Y < finrank ℤ (X i) then some (.inl Y)
    else (tableImprovementEndpointTest (hg := hg i) (e i) (table i) (T i) Y (degree i)).map
      (fun y => .inr (.inr y))
  have h2j : PolyU Γ fun i => 2*j i := (Poly.un_const 2).un_mul hj
  have hr : PolyU Γ R := (Maps.Family.alpha (hg := hg) hδ hg' h2j roomBound).base.enum.enumCard
  have sPoly : Poly Γ s' := hs.rat_div (hΘ.rat_natCast.rat_pow (Poly.un_const 2))
  let Δ := Γ.ext Form fun i c => raw i = .inl c
  have formOut : Poly Δ fun i => afterForm i.1 i.2.1 := by
    have c : Poly Δ fun i => i.2.1 := Poly.var
    exact (tableImprovementNormalize_poly hn.weaken hr.weaken hm.weaken hT.weaken hTable.weaken
      c.fst c.snd.fst c.snd.snd sPoly.weaken).inl.inr.some
  let Ω := Γ.ext Cut fun i Y => raw i = .inr Y
  have cutOut : Poly Ω fun i => afterCut i.1 i.2.1 := by
    have Y : Poly Ω fun i => i.2.1 := Poly.var
    have rz := Y.un_zrank.toPoly
    have rr : Poly Ω fun i => finrank ℤ (X i.1) := hX.un_zrank.toPoly.weaken
    have test : Poly Ω fun i => n i.1 < finrank ℤ i.2.1 ∧ finrank ℤ i.2.1 < finrank ℤ (X i.1) :=
      (((hn.toPoly.weaken.nat_lt rz).decide).bool_and ((rz.nat_lt rr).decide)).eq_true.congr_iff
        fun _ => by simp only [Bool.and_eq_true, decide_eq_true_eq]
    have endpoint := tableImprovementEndpointTest_poly (fun i : Ω.ι => hg i.1) hn.weaken hδ.weaken
      hg'.weaken hj.weaken roomBound.weaken hTable.weaken hT.weaken Y (fun i => fg i.1 i.2.1 i.2.2) hdegree.weaken
    exact Poly.ite' test Y.inl.some (endpoint.option_map (Poly.var.inr.inr))
  exact (Poly.sumCases (f := afterForm) (g := afterCut) hraw formOut cutOut).congr
    fun i => by cases raw i <;> rfl

private theorem smoothImprovementTrial_cut_le {n r u δ g j : ℕ} [Part3.Apps] [Pow2Rule]
    (p Θ : ℕ) (table : Fin n → Fin n → Fin n → ℚ) (one : Fin n → ℚ) (x : WrittenLattice n δ)
    (e : Fin r ≃ SST ((2*j) • ω δ g)) (f : Fin u ≃ SST (j • ω δ g))
    (a₀ s : ℚ) (q G : WrittenCovariance (n := n) (r := r)) (χ : Fin r → Fin n → ℚ)
    (X Y : WrittenImprovementState n r) (ans : AllowedAnswers (WrittenImprovementSig n))
    (pass : (smoothImprovementTrial p Θ table one x e f a₀ s q G χ X).Out ans (some (.inr Y))) :
    Y ≤ X := by
  classical
  obtain ⟨S,_,reply,_,h⟩ := smoothImprovementTrial_out p Θ table one x e f a₀ s q G χ X ans pass
  cases reply with
  | inl c =>
    simp only [tableWrittenImprovementReply, Sum.elim_inl] at h
    split at h
    · have eq := Option.some.inj h
      cases eq
    · contradiction
  | inr z =>
    simp only [tableWrittenImprovementReply, Sum.elim_inr] at h
    split at h
    · have eq := Sum.inr.inj (Option.some.inj h)
      rw [← eq]
      exact inf_le_left
    · contradiction

set_option maxHeartbeats 1800000 in
theorem smoothImprovementAdvanceTrial_feas (cs power : ℕ) [Part3.Apps] [Pow2Rule]
    (hg : ∀ i, g i ∈ Set.Ioo 0 (δ i)) {table : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {one : ∀ i, Fin (n i) → ℚ}
    {x : ∀ i, WrittenLattice (n i) (δ i)} {a₀ s degree : Γ.ι → ℚ}
    {T q G : ∀ i, WrittenCovariance (n := n i) (r := width δ g j i)}
    {χ : ∀ i, Fin (width δ g j i) → Fin (n i) → ℚ}
    {X : ∀ i, WrittenImprovementState (n i) (width δ g j i)}
    (hp : Poly Γ p) (hΘ : Poly Γ Θ) (hn : PolyU Γ n) (hδ : PolyU Γ δ)
    (hg' : Poly Γ g) (hj : PolyU Γ j) (roomBound : PBd Γ fun i => room (δ i) (2*(2*j i)))
    (hTable : Poly Γ table) (ho : Poly Γ one) (hx : Poly Γ x) (ha₀ : Poly Γ a₀) (hs : Poly Γ s) (hdegree : Poly Γ degree)
    (hT : Poly Γ T) (hq : Poly Γ q) (hG : Poly Γ G) (hχ : Poly Γ χ) (hX : Poly Γ X)
    (fg : ∀ i, (X i).FG) :
    Feas Γ (fun i => (baseAns cs).add (writtenPlaneAnswers (n i) power)) fun i =>
      smoothImprovementAdvanceTrial (hg := hg i) (p i) (Θ i) (table i) (one i) (x i)
        (Enumeration.equiv (SST ((2*j i) • ω (δ i) (g i))))
        (Enumeration.equiv (SST (j i • ω (δ i) (g i))))
        (a₀ i) (s i) (degree i) (T i) (q i) (G i) (χ i) (X i) := by
  let e i := Enumeration.equiv (SST ((2*j i) • ω (δ i) (g i)))
  let f i := Enumeration.equiv (SST (j i • ω (δ i) (g i)))
  let ans i := (baseAns cs).add (writtenPlaneAnswers (n i) power)
  let trial i := smoothImprovementTrial (p i) (Θ i) (table i) (one i) (x i) (e i) (f i)
    (a₀ i) (s i) (q i) (G i) (χ i) (X i)
  let Δ := Γ.ext (fun i => WrittenImprovementTrialResult (n i) (width δ g j i))
    (fun i a => (trial i).Out (ans i) (some a))
  have raw := smoothImprovementTrial_feas cs power hg hp hΘ hn hδ hg' hj
    (roomBound.of_le fun i => room_mono (δ i) (by omega)) hTable ho hx ha₀ hs hq hG hχ hX fg
  unfold smoothImprovementAdvanceTrial
  apply raw.andThen
  apply Feas.step []
  apply smoothImprovementAdvance_poly (Γ := Δ) (fun i => hg i.1) (hn.toPoly.nat_mul hp).weaken hΘ.weaken
    hn.weaken hδ.weaken hg'.weaken hj.weaken roomBound.weaken hTable.weaken hs.weaken hdegree.weaken
    hT.weaken hX.weaken Poly.var
  intro i Y eq
  have pass : (trial i.1).Out (ans i.1) (some (.inr Y)) := eq ▸ i.2.2
  exact (fg i.1).of_le (smoothImprovementTrial_cut_le (p i.1) (Θ i.1) (table i.1) (one i.1) (x i.1)
    (e i.1) (f i.1) (a₀ i.1) (s i.1) (q i.1) (G i.1) (χ i.1) (X i.1) Y (ans i.1) pass)

set_option maxHeartbeats 3400000 in
/-- The whole bounded search has polynomial cost. All intermediate
canonical groups are computed by the same bounded family of intersections
of the original group with accumulated field equations. -/
theorem smoothImprovementSearch_feas (cs power : ℕ) [Part3.Apps] [Pow2Rule]
    (hg : ∀ i, g i ∈ Set.Ioo 0 (δ i)) {attempts : Γ.ι → ℕ} {table : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {one : ∀ i, Fin (n i) → ℚ}
    {x : ∀ i, WrittenLattice (n i) (δ i)} {a₀ s degree : Γ.ι → ℚ}
    {T q G : ∀ i, WrittenCovariance (n := n i) (r := width δ g j i)}
    {χ : ∀ i, Fin (width δ g j i) → Fin (n i) → ℚ}
    {X : ∀ i, WrittenImprovementState (n i) (width δ g j i)}
    (hN : PolyU Γ attempts) (hp : Poly Γ p) (hΘ : Poly Γ Θ) (hn : PolyU Γ n) (hδ : PolyU Γ δ)
    (hg' : Poly Γ g) (hj : PolyU Γ j) (roomBound : PBd Γ fun i => room (δ i) (2*(2*j i)))
    (tbl : Poly Γ table) (ho : Poly Γ one) (hx : Poly Γ x) (ha₀ : Poly Γ a₀) (hs : Poly Γ s) (hdegree : Poly Γ degree)
    (hT : Poly Γ T) (hq : Poly Γ q) (hG : Poly Γ G) (hχ : Poly Γ χ) (hX : Poly Γ X)
    (fg : ∀ i, (X i).FG) :
    Feas Γ (fun i => (baseAns cs).add (writtenPlaneAnswers (n i) power)) fun i =>
      smoothImprovementSearch (hg := hg i) (attempts i) (p i) (Θ i) (table i) (one i) (x i)
        (Enumeration.equiv (SST ((2*j i) • ω (δ i) (g i))))
        (Enumeration.equiv (SST (j i • ω (δ i) (g i))))
        (a₀ i) (s i) (degree i) (T i) (q i) (G i) (χ i) (X i) := by
  let R := width δ g j
  let Row i := Fin (R i) → Fin (n i) → ℚ
  let e i := Enumeration.equiv (SST ((2*j i) • ω (δ i) (g i)))
  let f i := Enumeration.equiv (SST (j i • ω (δ i) (g i)))
  let draw i := smoothImprovementDraw (p i) (Θ i) (table i) (one i) (x i) (e i) (f i) (s i) (q i) (G i) (χ i)
  let Sample i (S : WrittenImprovementSample (n i) (R i)) := (draw i).Out (baseAns cs) (some S)
  let Eqn i := writtenImprovementEquationPossible (table i) (χ i) (Θ i) power (Sample i)
  let Inv i (Y : WrittenImprovementState (n i) (R i)) :=
    ∃ l : List (Row i), Y = writtenImprovementCutHistory (table i) (X i) l ∧
      l.length + finrank ℤ Y ≤ R i*n i ∧ ∀ a ∈ l, Eqn i a
  have h2j : PolyU Γ fun i => 2*j i := (Poly.un_const 2).un_mul hj
  have hr : PolyU Γ R := (Maps.Family.alpha (hg := hg) hδ hg' h2j roomBound).base.enum.enumCard
  have ranks : PBd Γ fun i => R i*n i := (hr.un_mul hn).bd
  have rankUpper (i : Γ.ι) (Y : WrittenImprovementState (n i) (R i)) :
      finrank ℤ Y ≤ R i*n i := by
    refine (finrank_le_qdim Y).trans_eq ?_
    change Enumeration.card (Fin (R i)) * (Enumeration.card (Fin (n i))*1) = _
    simp
  have drawTime := smoothImprovementDraw_feas cs hg hp hΘ hn hδ hg' hj
    (roomBound.of_le fun i => room_mono (δ i) (by omega)) tbl ho hx hs hq hG hχ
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
  have stepTime := smoothImprovementAdvanceTrial_feas (Γ := Δ) cs power (fun i => hg i.1)
    hp.weaken hΘ.weaken hn.weaken hδ.weaken hg'.weaken hj.weaken roomBound.weaken tbl.weaken ho.weaken hx.weaken
    ha₀.weaken hs.weaken hdegree.weaken hT.weaken hq.weaken hG.weaken hχ.weaken Poly.var stateFG
  unfold smoothImprovementSearch
  refine periodBoundedRankDescent_feas Inv (fun _ Y => finrank ℤ Y) hN hX stepTime
    small (ranks.of_le fun i => rankUpper i (X i)) ?_ ?_
  · intro i
    exact ⟨[],(writtenImprovementCutHistory_nil (table i) (X i)).symm,
      by simpa only [List.length_nil, zero_add] using rankUpper i (X i),by simp⟩
  · intro i Y Z inv out
    obtain ⟨less,S,z,fromDraw,reply,cut⟩ := smoothImprovementAdvanceTrial_next (p i) (Θ i)
      (table i) (one i) (x i) (e i) (f i) (a₀ i) (s i) (degree i) (T i) (q i) (G i) (χ i)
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

end PrimeFiltration
