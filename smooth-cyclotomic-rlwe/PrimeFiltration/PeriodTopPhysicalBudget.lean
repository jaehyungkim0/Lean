import PrimeFiltration.PeriodTopWrittenSize

namespace PrimeFiltration.OneField

open QL QL.Approx QL.Boot Real

theorem periodTopTowerShare_poly {Γ : Ctx} {x : Γ.ι → PeriodTopHighInput}
    (C a : ℕ) (hp : PolyU Γ fun i => (x i).1.input.conductor) :
    Poly Γ fun i => periodTopTowerShare C a (x i) := by
  have hb := periodTowerPrimeBound_poly hp
  have sz := hp.toPoly.un_size.un_add (Poly.un_const 1)
  have s := ((Poly.un_pow hb 2).un_mul sz).un_add (Poly.un_pow hb 4)
  have exponent := (Poly.un_const (a*(2*C+2)+2)).un_mul s
  exact (Poly.const 2).nat_pow exponent

theorem periodTopHighRoom_poly {Γ : Ctx} {x : Γ.ι → PeriodTopHighInput}
    (hp : PolyU Γ fun i => (x i).1.input.conductor)
    (hn : PolyU Γ fun i => (x i).1.input.degreePred+1)
    (hδ : PolyU Γ fun i => (x i).1.input.rank) :
    Poly Γ fun i => periodTopHighRoom (x i) := by
  let η i := periodExactTolerance (x i).1.input.degreePred.succ
  have hη : Poly Γ η := (Poly.const (1:ℚ)).rat_div ((Poly.const 4).rat_mul hn.toPoly.rat_natCast)
  have N := periodCalibration_poly hp hn
  have sizes := Poly.num_sizes N hδ hη (fun i => (x i).1.ok (x i).2)
  have rpow := Poly.un_pow hδ 2
  have room := ((Poly.const 2).nat_mul sizes.snd.fst |>.nat_add (Poly.const 2)).nat_pow rpow
  have mat := hp.toPoly.nat_pow (hδ.un_mul hδ)
  exact hp.toPoly.nat_max (mat.nat_max room)

noncomputable def periodTopBudgetRoom (C a : ℕ) (x : PeriodTopInstance) : ℕ :=
  if h : 2 ≤ x.input.rank then periodTopClosedRoom C a ⟨x,h⟩ else 1

theorem periodTopBudgetRoom_poly (C a : ℕ) :
    Poly periodTopGiven fun x => periodTopBudgetRoom C a x := by
  let P (x : PeriodTopInstance) := 2 ≤ x.input.rank
  let Γ := periodTopGiven.sub P
  let X (i : Γ.ι) : PeriodTopHighInput := i
  have hp : PolyU Γ fun i => (X i).1.input.conductor := periodTopGiven_conductor.weakenSub
  have hn : PolyU Γ fun i => (X i).1.input.degreePred+1 := periodTopGiven_degree.weakenSub
  have hδ : PolyU Γ fun i => (X i).1.input.rank := periodTopGiven_rank.weakenSub
  have t : Poly periodTopGiven P := (Poly.const 2).nat_le periodTopGiven_rank.toPoly
  unfold periodTopBudgetRoom
  exact Poly.dite t
    ((periodTopHighRoom_poly hp hn hδ).nat_max (periodTopTowerShare_poly C a hp)) (.const _)

noncomputable def periodTopBudgetDegree (C a : ℕ) (x : PeriodTopInstance) : ℕ :=
  2^(periodTopBudgetRoom C a x).size

theorem periodTopBudgetDegree_poly (C a : ℕ) :
    Poly periodTopGiven fun x => periodTopBudgetDegree C a x :=
  (Poly.const 2).nat_pow (periodTopBudgetRoom_poly C a).un_size

end PrimeFiltration.OneField
