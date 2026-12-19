import PrimeFiltration.PeriodImprovementAdvanceRelation
import PrimeFiltration.PeriodImprovementTrialRelation
import PrimeFiltration.PeriodImprovementEndpointTestCost
import PrimeFiltration.PeriodImprovementTrialCost

namespace PrimeFiltration.OneField

open QL QL.P01 QL.Shape QL.Square QL.Maps Matrix Module

variable {Γ : Ctx} {p Θ n δ g j : Γ.ι → ℕ}

private noncomputable abbrev width (δ g j : Γ.ι → ℕ) (i : Γ.ι) :=
  Enumeration.card (SST ((2*j i) • ω (δ i) (g i)))

set_option maxHeartbeats 1800000 in
theorem writtenImprovementAdvance_poly (hg : ∀ i, g i ∈ Set.Ioo 0 (δ i))
    {cells : Γ.ι → List (List ℕ)} {s degree : Γ.ι → ℚ}
    {T : ∀ i, WrittenCovariance (n := n i) (r := width δ g j i)}
    {X : ∀ i, WrittenImprovementState (n i) (width δ g j i)}
    {raw : ∀ i, WrittenImprovementTrialResult (n i) (width δ g j i)}
    (hp : Poly Γ p) (hΘ : Poly Γ Θ) (hn : PolyU Γ n) (hδ : PolyU Γ δ)
    (hg' : Poly Γ g) (hj : PolyU Γ j) (roomBound : PBd Γ fun i => room (δ i) (2*(2*j i)))
    (hcells : Poly Γ cells) (hs : Poly Γ s) (hdegree : Poly Γ degree) (hT : Poly Γ T)
    (hX : Poly Γ X) (hraw : Poly Γ raw)
    (fg : ∀ i Y, raw i = Sum.inr Y → Y.FG) :
    Poly Γ fun i => writtenImprovementAdvance (hg := hg i) (p i) (Θ i) (cells i)
      (Enumeration.equiv (SST ((2*j i) • ω (δ i) (g i)))) (T i) (s i) (degree i) (X i) (raw i) := by
  classical
  let R := width δ g j
  let Form i := WrittenNormalizedMajorant (n i) (R i)
  let Cut i := WrittenImprovementState (n i) (R i)
  let Out i := Option (Cut i ⊕ WrittenImprovementResult (n i) (R i))
  let e i := Enumeration.equiv (SST ((2*j i) • ω (δ i) (g i)))
  let table i := periodMultiplicationTable (p i) (readPeriodCells (n i) (cells i))
  let s' i := s i/(Θ i : ℚ)^2
  let afterForm i (c : Form i) : Out i :=
    some (.inr (.inl (writtenImprovementNormalize (p i) (table i) (T i) (s' i) c)))
  let afterCut i (Y : Cut i) : Out i :=
    if n i < finrank ℤ Y ∧ finrank ℤ Y < finrank ℤ (X i) then some (.inl Y)
    else (writtenImprovementEndpointTest (hg := hg i) (e i) (table i) (T i) Y (degree i)).map
      (fun y => .inr (.inr y))
  have hm : PolyU Γ fun i => 2*j i := (Poly.un_const 2).un_mul hj
  have hr : PolyU Γ R := (Maps.Family.alpha (hg := hg) hδ hg' hm roomBound).base.enum.enumCard
  have tablePoly : Poly Γ table := periodMultiplicationTable_poly hp (readPeriodCells_poly hn hcells)
  have sPoly : Poly Γ s' := hs.rat_div (hΘ.rat_natCast.rat_pow (Poly.un_const 2))
  let Δ := Γ.ext Form fun i c => raw i = .inl c
  have formOut : Poly Δ fun i => afterForm i.1 i.2.1 := by
    have c : Poly Δ fun i => i.2.1 := Poly.var
    exact (writtenImprovementNormalize_poly hn.weaken hr.weaken hp.weaken hT.weaken tablePoly.weaken
      c.fst c.snd.fst c.snd.snd sPoly.weaken).inl.inr.some
  let Ω := Γ.ext Cut fun i Y => raw i = .inr Y
  have cutOut : Poly Ω fun i => afterCut i.1 i.2.1 := by
    have Y : Poly Ω fun i => i.2.1 := Poly.var
    have rz := Y.un_zrank.toPoly
    have rr : Poly Ω fun i => finrank ℤ (X i.1) := hX.un_zrank.toPoly.weaken
    have test : Poly Ω fun i => n i.1 < finrank ℤ i.2.1 ∧ finrank ℤ i.2.1 < finrank ℤ (X i.1) :=
      (((hn.toPoly.weaken.nat_lt rz).decide).bool_and ((rz.nat_lt rr).decide)).eq_true.congr_iff
        fun _ => by simp only [Bool.and_eq_true, decide_eq_true_eq]
    have endpoint := writtenImprovementEndpointTest_poly (fun i : Ω.ι => hg i.1) hn.weaken hδ.weaken
      hg'.weaken hj.weaken roomBound.weaken tablePoly.weaken hT.weaken Y (fun i => fg i.1 i.2.1 i.2.2) hdegree.weaken
    exact Poly.ite' test Y.inl.some (endpoint.option_map (Poly.var.inr.inr))
  exact (Poly.sumCases (f := afterForm) (g := afterCut) hraw formOut cutOut).congr
    fun i => by cases raw i <;> rfl

private theorem writtenImprovementTrial_cut_le {n r u δ g j : ℕ} [Part3.Apps] [Pow2Rule]
    (p Θ : ℕ) (cells : List (List ℕ)) (x : WrittenLattice n δ)
    (e : Fin r ≃ SST ((2*j) • ω δ g)) (f : Fin u ≃ SST (j • ω δ g))
    (a₀ s : ℚ) (q G : WrittenCovariance (n := n) (r := r)) (χ : Fin r → Fin n → ℚ)
    (X Y : WrittenImprovementState n r) (ans : AllowedAnswers (WrittenImprovementSig n))
    (pass : (writtenImprovementTrial p Θ cells x e f a₀ s q G χ X).Out ans (some (.inr Y))) :
    Y ≤ X := by
  classical
  obtain ⟨S,_,reply,_,h⟩ := writtenImprovementTrial_out p Θ cells x e f a₀ s q G χ X ans pass
  cases reply with
  | inl c =>
    simp only [writtenImprovementReply, Sum.elim_inl] at h
    split at h
    · have eq := Option.some.inj h
      cases eq
    · contradiction
  | inr z =>
    simp only [writtenImprovementReply, Sum.elim_inr] at h
    split at h
    · have eq := Sum.inr.inj (Option.some.inj h)
      rw [← eq]
      exact inf_le_left
    · contradiction

set_option maxHeartbeats 1800000 in
theorem writtenImprovementAdvanceTrial_feas (cs power : ℕ) [Part3.Apps] [Pow2Rule]
    (hg : ∀ i, g i ∈ Set.Ioo 0 (δ i)) {cells : Γ.ι → List (List ℕ)}
    {x : ∀ i, WrittenLattice (n i) (δ i)} {a₀ s degree : Γ.ι → ℚ}
    {T q G : ∀ i, WrittenCovariance (n := n i) (r := width δ g j i)}
    {χ : ∀ i, Fin (width δ g j i) → Fin (n i) → ℚ}
    {X : ∀ i, WrittenImprovementState (n i) (width δ g j i)}
    (hp : Poly Γ p) (hΘ : Poly Γ Θ) (hn : PolyU Γ n) (hδ : PolyU Γ δ)
    (hg' : Poly Γ g) (hj : PolyU Γ j) (roomBound : PBd Γ fun i => room (δ i) (2*(2*j i)))
    (hcells : Poly Γ cells) (hx : Poly Γ x) (ha₀ : Poly Γ a₀) (hs : Poly Γ s) (hdegree : Poly Γ degree)
    (hT : Poly Γ T) (hq : Poly Γ q) (hG : Poly Γ G) (hχ : Poly Γ χ) (hX : Poly Γ X)
    (fg : ∀ i, (X i).FG) :
    Feas Γ (fun i => (baseAns cs).add (writtenPlaneAnswers (n i) power)) fun i =>
      writtenImprovementAdvanceTrial (hg := hg i) (p i) (Θ i) (cells i) (x i)
        (Enumeration.equiv (SST ((2*j i) • ω (δ i) (g i))))
        (Enumeration.equiv (SST (j i • ω (δ i) (g i))))
        (a₀ i) (s i) (degree i) (T i) (q i) (G i) (χ i) (X i) := by
  let e i := Enumeration.equiv (SST ((2*j i) • ω (δ i) (g i)))
  let f i := Enumeration.equiv (SST (j i • ω (δ i) (g i)))
  let ans i := (baseAns cs).add (writtenPlaneAnswers (n i) power)
  let trial i := writtenImprovementTrial (p i) (Θ i) (cells i) (x i) (e i) (f i)
    (a₀ i) (s i) (q i) (G i) (χ i) (X i)
  let Δ := Γ.ext (fun i => WrittenImprovementTrialResult (n i) (width δ g j i))
    (fun i a => (trial i).Out (ans i) (some a))
  have raw := writtenImprovementTrial_feas cs power hg hp hΘ hn hδ hg' hj
    (roomBound.of_le fun i => room_mono (δ i) (by omega)) hcells hx ha₀ hs hq hG hχ hX fg
  unfold writtenImprovementAdvanceTrial
  apply raw.andThen
  apply Feas.step []
  apply writtenImprovementAdvance_poly (Γ := Δ) (fun i => hg i.1) hp.weaken hΘ.weaken
    hn.weaken hδ.weaken hg'.weaken hj.weaken roomBound.weaken hcells.weaken hs.weaken hdegree.weaken
    hT.weaken hX.weaken Poly.var
  intro i Y eq
  have pass : (trial i.1).Out (ans i.1) (some (.inr Y)) := eq ▸ i.2.2
  exact (fg i.1).of_le (writtenImprovementTrial_cut_le (p i.1) (Θ i.1) (cells i.1) (x i.1)
    (e i.1) (f i.1) (a₀ i.1) (s i.1) (q i.1) (G i.1) (χ i.1) (X i.1) Y (ans i.1) pass)

end PrimeFiltration.OneField
