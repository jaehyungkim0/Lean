import PrimeFiltration.PeriodBirdDeterminant

namespace PrimeFiltration.OneField
open QL Matrix

section
variable {Γ : Ctx} {n r : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {A : ∀ i, Matrix (Fin (r i)) (Fin (r i)) (Fin (n i) → ℚ)}

private theorem periodBirdStep_poly
    {x : ∀ i, PeriodMatrixAddress (n i) (r i) → ℚ}
    (hn : PolyEnum Γ fun i => Fin (n i)) (hr : PolyEnum Γ fun i => Fin (r i))
    (hT : Poly Γ T) (hA : Poly Γ A) (hx : Poly Γ x) :
    Poly Γ fun i => periodBirdStep (T i) (A i) (x i) := by
  let J i := PeriodMatrixAddress (n i) (r i)
  let Ω := Γ.all J
  apply Poly.lam ((hr.prod hr).prod hn)
  let q : Poly Ω fun v => v.2.1 := Poly.var
  have tail : Poly Ω fun v => Finset.Ioi v.2.1.1.1 := Poly.finset_Ioi hr.weaken q.fst.fst
    (Poly.fin_le Poly.var.fst Poly.var.snd)
  let Δ := Ω.ext (fun v => Fin (r v.1)) fun v k => k ∈ Finset.Ioi v.2.1.1.1
  have k : Poly Δ fun v => v.2.1 := Poly.var
  have a : Poly Δ fun v => v.1.2.1.2 := q.snd.weaken
  have i : Poly Δ fun v => v.1.2.1.1.1 := q.fst.fst.weaken
  have j : Poly Δ fun v => v.1.2.1.1.2 := q.fst.snd.weaken
  have sub (z w : ∀ v : Δ.ι, Fin (r v.1.1)) (hz : Poly Δ z) (hw : Poly Δ w) :
      Poly Δ fun v b => x v.1.1 ((z v,w v),b) := by
    apply Poly.lam hn.weaken.weaken
    exact hx.weaken.weaken.weaken.app ((hz.weaken.mk hw.weaken).mk Poly.var)
  have left := (periodProduct_poly hT.weaken.weaken ((hA.weaken.weaken.app i).app j)
    (sub _ _ k k)).app a
  have right := (periodProduct_poly hT.weaken.weaken ((hA.weaken.weaken.app k).app j)
    (sub _ _ i k)).app a
  exact ((Poly.finset_sum (Poly.const (1 : ℚ)) tail left).rat_neg).rat_add
    (Poly.finset_sum (Poly.const (1 : ℚ)) tail right)

private theorem periodBirdMatrix_poly
    (hn : PolyEnum Γ fun i => Fin (n i)) (hr : PolyEnum Γ fun i => Fin (r i))
    (hT : Poly Γ T) (hA : Poly Γ A) :
    Poly Γ fun i => periodBirdMatrix (T i) (A i) := by
  let enum := (hr.prod hr).prod hn
  let Δ := Γ.all fun i => PeriodMatrixAddress (n i) (r i)
  have input : Poly Δ fun p => (Pi.single p.2.1 1 : PeriodMatrixAddress (n p.1) (r p.1) → ℚ) :=
    Poly.pi_single enum.weaken Poly.var (Poly.const (1 : ℚ)) (Poly.const (0 : ℚ))
  have values := periodBirdStep_poly hn.weaken hr.weaken hT.weaken hA.weaken input
  have columns := Poly.lam (f := fun i q => periodBirdStep (T i) (A i) (Pi.single q 1)) enum values
  refine (Poly.transpose enum columns).congr fun i => ?_
  apply Matrix.ext
  intro a b
  simp only [periodBirdMatrix, LinearMap.toMatrix'_apply]
  rfl

set_option maxHeartbeats 1300000 in
/-- The binary encoding of every intermediate determinant is polynomially
bounded with a single program for all matrix ranks and period degrees. -/
theorem periodBirdDetCoeff_poly (hn : PolyU Γ n) (hr : PolyU Γ r)
    (hT : Poly Γ T) (hA : Poly Γ A) :
    Poly Γ fun i => periodBirdDetCoeff (T i) (A i) := by
  let en := PolyEnum.fin hn
  let er := PolyEnum.fin hr
  let ei := (er.prod er).prod en
  let Δ := Γ.all fun i => PeriodMatrixAddress (n i) (r i)
  have q : Poly Δ fun v => v.2.1 := Poly.var
  have start : Poly Γ fun i (v : PeriodMatrixAddress (n i) (r i)) => A i v.1.1 v.1.2 v.2 :=
    Poly.lam ei (((hA.weaken.app q.fst.fst).app q.fst.snd).app q.snd)
  have steps : PolyU Γ fun i => r i - 1 := hr.un_sub (Poly.un_const 1)
  have M := periodBirdMatrix_poly en er hT hA
  have result := Poly.mulVec (Poly.const (1 : ℚ))
    (Poly.matrix_pow (Poly.const (1 : ℚ)) M steps) start
  have sign := (Poly.const (-1 : ℚ)).rat_pow steps
  let P (i : Γ.ι) := 0 < r i
  let Ω := Γ.sub P
  have yes : Poly Ω fun p => (-1 : ℚ)^(r p.1-1) • fun a =>
      ((periodBirdMatrix (T p.1) (A p.1))^(r p.1-1) *ᵥ fun q => A p.1 q.1.1 q.1.2 q.2)
        ((⟨0,p.2⟩,⟨0,p.2⟩),a) := by
    apply Poly.lam en.weakenSub
    let Δ' := Ω.all fun p => Fin (n p.1)
    have a : Poly Δ' fun p => p.2.1 := Poly.var
    have zero : Poly Δ' fun p => (⟨0,p.1.2⟩ : Fin (r p.1.1)) := Poly.fin_mk (Poly.const 0)
    exact sign.weakenSub.weaken.rat_mul (result.weakenSub.weaken.app ((zero.mk zero).mk a))
  exact Poly.dite (Poly.nat_lt (Poly.const 0) hr.toPoly) yes
    (Poly.lam en.weakenSub (Poly.const (-1 : ℚ)))

end
end PrimeFiltration.OneField
