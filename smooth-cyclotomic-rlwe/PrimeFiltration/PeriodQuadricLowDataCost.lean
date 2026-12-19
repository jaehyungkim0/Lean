import PrimeFiltration.PeriodQuadricLowData
import PrimeFiltration.PeriodQuadricFormsCost

namespace PrimeFiltration.OneField
open QL QL.P01 QL.Shape QL.Square QL.Maps Matrix

variable {Γ : Ctx} {n δ g j : Γ.ι → ℕ} {hg : ∀ i, g i ∈ Set.Ioo 0 (δ i)}

private abbrev quadricShape (i : Γ.ι) := AlphaEven (hg i) (2*j i)
private noncomputable abbrev quadricFibre (i : Γ.ι) (a : quadricShape (hg := hg) (j := j) i) :=
  Enumeration.card (SST a.1.nu)
private noncomputable abbrev quadricWidth (i : Γ.ι) :=
  Enumeration.card (SST ((2*j i) • ω (δ i) (g i)))
private noncomputable abbrev QuadricForm (i : Γ.ι) :=
  Matrix (Fin (quadricWidth (δ := δ) (g := g) (j := j) i))
    (Fin (quadricWidth (δ := δ) (g := g) (j := j) i)) (Fin (n i) → ℚ)

set_option maxHeartbeats 1200000 in
theorem rationalTableauComponentLift_poly (hδ : PolyU Γ δ) (hg' : Poly Γ g) (hj : PolyU Γ j)
    (roomBound : PBd Γ fun i => room (δ i) (2*(2*j i))) :
    Poly (Γ.all (quadricShape (hg := hg) (j := j))) fun q => rationalTableauComponentLift q.2.1
      (Enumeration.equiv (SST ((2*j q.1) • ω (δ q.1) (g q.1))))
      (Enumeration.equiv (SST q.2.1.1.nu)) := by
  let α := quadricShape (hg := hg) (j := j)
  let Δ := Γ.all α
  let r := quadricWidth (δ := δ) (g := g) (j := j)
  let e i := Enumeration.equiv (SST ((2*j i) • ω (δ i) (g i)))
  let f (i : Γ.ι) (a : α i) := Enumeration.equiv (SST a.1.nu)
  have hm : PolyU Γ fun i => 2*j i := (Poly.un_const 2).un_mul hj
  have hr : PolyU Γ r := (Maps.Family.alpha (hg := hg) hδ hg' hm roomBound).base.enum.enumCard
  let data := rationalTableauRoundingMaps_poly hg hδ hg' hj roomBound
  have source : Poly Δ fun q => rationalTableauRoundingLift q.2.1 (e q.1) (f q.1 q.2.1) := data.fst
  apply Poly.lam (PolyEnum.fin hr.weaken)
  apply Poly.lam (PolyEnum.fin hr.weaken.weaken)
  let Ω := (Δ.all fun q => Fin (r q.1)).all fun q => Fin (r q.1.1)
  have i : Poly Ω fun q => q.1.2.1 := Poly.var.weaken
  have l : Poly Ω fun q => q.2.1 := Poly.var
  have left : Poly Ω fun q => finSumFinEquiv (Sum.inl (β := Fin (r q.1.1.1)) q.1.2.1) :=
    hr.toPoly.weaken.weaken.weaken.fin_sumEquiv (Poly.inl i)
  have right : Poly Ω fun q => finSumFinEquiv (Sum.inr (α := Fin (r q.1.1.1)) q.2.1) :=
    hr.toPoly.weaken.weaken.weaken.fin_sumEquiv (Poly.inr l)
  refine ((source.weaken.weaken.app left).app right).congr fun q => ?_
  funext k
  simp only [rationalTableauRoundingLift, roundingBlockCoordinates, Equiv.trans_apply,
    Equiv.symm_apply_apply]
  rfl

set_option maxHeartbeats 1900000 in
theorem writtenQuadricLowError_poly {Y : ∀ i, QuadricForm (n := n) (δ := δ) (g := g) (j := j) i}
    {B : ∀ i, Finset (quadricShape (hg := hg) (j := j) i)}
    {χ : ∀ i, WrittenTableauFunctionals (n i) (quadricFibre (hg := hg) (j := j) i)}
    (hn : PolyU Γ n) (hδ : PolyU Γ δ) (hg' : Poly Γ g) (hj : PolyU Γ j)
    (roomBound : PBd Γ fun i => room (δ i) (2*(2*j i)))
    (hY : Poly Γ Y) (hB : Poly Γ B) (hχ : Poly Γ χ) :
    Poly Γ fun i => writtenQuadricLowError
      (Enumeration.equiv (SST ((2*j i) • ω (δ i) (g i)))) (fun a => Enumeration.equiv (SST a.1.nu))
      (B i) (Y i) (χ i) := by
  let α := quadricShape (hg := hg) (j := j)
  let s := quadricFibre (hg := hg) (j := j)
  let r := quadricWidth (δ := δ) (g := g) (j := j)
  let Δ := Γ.all α
  let Ω := Δ.all fun q => α q.1
  let e i := Enumeration.equiv (SST ((2*j i) • ω (δ i) (g i)))
  let f (i : Γ.ι) (a : α i) := Enumeration.equiv (SST a.1.nu)
  let L (i : Γ.ι) (a : α i) := rationalTableauRoundingTheta a (e i) (f i a)
  let P (i : Γ.ι) (a : α i) := rationalTableauRoundingComp a (e i) (f i a)
  let A (i : Γ.ι) (a : α i) := rationalTableauComponentLift a (e i) (f i a)
  let c (i : Γ.ι) (a : α i) := writtenFilteredCenter (B i) (Y i) (L i) (P i) (χ i) a
  have hm : PolyU Γ fun i => 2*j i := (Poly.un_const 2).un_mul hj
  have ha : PolyEnum Γ α := PolyEnum.alphaEven (hg := hg) hδ hg' hm roomBound
  have hr : PolyU Γ r := (Maps.Family.alpha (hg := hg) hδ hg' hm roomBound).base.enum.enumCard
  let child := Flags.nu (hg := fun q : Δ.ι => hg q.1) hg'.weaken hm.weaken roomBound.weaken
    (show Poly Δ fun q => q.2.1.1 from Poly.var.val)
  have hs : PolyU Δ fun q => s q.1 q.2.1 := child.enum.enumCard
  let child' := Flags.nu (hg := fun q : Ω.ι => hg q.1.1) hg'.weaken.weaken hm.weaken.weaken
    roomBound.weaken.weaken (show Poly Ω fun q => q.2.1.1 from Poly.var.val)
  have hs' : PolyU Ω fun q => s q.1.1 q.2.1 := child'.enum.enumCard
  have maps := rationalTableauRoundingMaps_poly hg hδ hg' hj roomBound
  have hL : Poly Δ fun q => L q.1 q.2.1 := maps.snd.fst
  have hP : Poly Δ fun q => P q.1 q.2.1 := maps.snd.snd
  have hL' : Poly Ω fun q => L q.1.1 q.2.1 :=
    (Poly.lam (f := L) ha hL).weaken.weaken.app Poly.var
  have ha₀ : Poly Δ fun q => q.2.1 := Poly.var
  have ha₁ : Poly Ω fun q => q.1.2.1 := Poly.var.weaken
  have ha₂ : Poly Ω fun q => q.2.1 := Poly.var
  have hχ' : Poly Ω fun q => χ q.1.1 q.2.1 := hχ.weaken.weaken.app ha₂
  have order : Poly Ω fun q => q.2.1 < q.1.2.1 :=
    (((PolyLe.alphaEven (hg := hg) hδ hg' hm roomBound).weaken.weaken.app ha₁).app ha₂).not.congr_iff
      fun _ => not_le
  have center : Poly Δ fun q => c q.1 q.2.1 :=
    writtenFilteredCenter_poly (Γ := Δ) (α := fun q => α q.1) (a := fun q => q.2.1)
      (s := fun q => s q.1) (L := fun q => L q.1) (P := fun q => P q.1) (χ := fun q => χ q.1)
      hn.weaken hr.weaken hB.weaken hY.weaken hs' hs hL' hχ' hP order
  have functional : Poly Δ fun q => χ q.1 q.2.1 := hχ.weaken.app ha₀
  have error := periodRationalVectorScale_poly hn.weaken hs
    (periodWrittenVectorSub_poly hn.weaken hs functional center) (Poly.const 2)
  have hA : Poly Δ fun q => A q.1 q.2.1 := rationalTableauComponentLift_poly hδ hg' hj roomBound
  exact writtenFilteredRoundedSum_poly (L := A) (χ := fun i a => (2 : ℚ) • (χ i a - c i a))
    hn hr hB hs hA error

set_option maxHeartbeats 1300000 in
theorem writtenQuadricLowData_poly {Q Ψ : ∀ i, QuadricForm (n := n) (δ := δ) (g := g) (j := j) i}
    {lam : Γ.ι → ℚ}
    {χ : ∀ i, WrittenTableauFunctionals (n i) (quadricFibre (hg := hg) (j := j) i)}
    (hn : PolyU Γ n) (hδ : PolyU Γ δ) (hg' : Poly Γ g) (hj : PolyU Γ j)
    (roomBound : PBd Γ fun i => room (δ i) (2*(2*j i))) (hLam : Poly Γ lam)
    (hQ : Poly Γ Q) (hΨ : Poly Γ Ψ) (hχ : Poly Γ χ) :
    Poly Γ fun i => writtenQuadricLowData
      (Enumeration.equiv (SST ((2*j i) • ω (δ i) (g i)))) (fun a => Enumeration.equiv (SST a.1.nu))
      (lam i) (Q i) (Ψ i) (χ i) := by
  let α := quadricShape (hg := hg) (j := j)
  let s := quadricFibre (hg := hg) (j := j)
  let r := quadricWidth (δ := δ) (g := g) (j := j)
  let Δ := Γ.all α
  let e i := Enumeration.equiv (SST ((2*j i) • ω (δ i) (g i)))
  let f (i : Γ.ι) (a : α i) := Enumeration.equiv (SST a.1.nu)
  let L (i : Γ.ι) (a : α i) := rationalTableauRoundingTheta a (e i) (f i a)
  let B i := writtenQuadricLowSet (hg i) (j i)
  have hm : PolyU Γ fun i => 2*j i := (Poly.un_const 2).un_mul hj
  have hr : PolyU Γ r := (Maps.Family.alpha (hg := hg) hδ hg' hm roomBound).base.enum.enumCard
  let child := Flags.nu (hg := fun q : Δ.ι => hg q.1) hg'.weaken hm.weaken roomBound.weaken
    (show Poly Δ fun q => q.2.1.1 from Poly.var.val)
  have hs : PolyU Δ fun q => s q.1 q.2.1 := child.enum.enumCard
  have hB : Poly Γ B := writtenQuadricLowSet_poly hg hδ hg' hj roomBound
  have maps := rationalTableauRoundingMaps_poly hg hδ hg' hj roomBound
  have hL : Poly Δ fun q => L q.1 q.2.1 := maps.snd.fst
  have χ' : Poly Δ fun q => χ q.1 q.2.1 := hχ.weaken.app Poly.var
  have F := writtenFilteredRoundedSum_poly (L := L) hn hr hB hs hL χ'
  have Y := periodRationalFormScale_poly hn hr (periodWrittenFormSub_poly hn hr hQ hΨ) hLam
  have err := writtenQuadricLowError_poly (hg := hg) hn hδ hg' hj roomBound Y hB hχ
  exact F.mk ((periodRationalFormScale_poly hn hr hΨ hLam).mk
    (periodWrittenFormAdd_poly hn hr (periodRationalFormScale_poly hn hr hQ hLam) err))

end PrimeFiltration.OneField
