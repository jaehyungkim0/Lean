import PrimeFiltration.SmoothTotientTableauCoins
import PrimeFiltration.PeriodTableauStateData
import PrimeFiltration.PeriodQuadricFlagFunctionalCost

namespace PrimeFiltration

open QL QL.P01 QL.Shape QL.Square Matrix OneField

variable {Γ : Ctx} {m N n δ j g : Γ.ι → ℕ} [∀ i, NeZero (m i)] {b : Γ.ι → ℚ}
    {D : ∀ i, Matrix (Fin (N i)) (Fin (n i)) ℚ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ} {one : ∀ i, Fin (n i) → ℚ}
    {x : ∀ i, WrittenLattice (n i) (δ i)}
    {B : ∀ i, Matrix (Fin (Enumeration.card (SST ((2*j i) • ω (δ i) (g i)))))
      (Fin (Enumeration.card (SST ((2*j i) • ω (δ i) (g i))))) (Fin (n i) → ℚ)}

set_option maxHeartbeats 1500000 in
theorem smoothTableauCoinTrial_uniform_feas (cs : ℕ)
    (hg : ∀ i, g i ∈ Set.Ioo 0 (δ i)) (hm : PolyU Γ m) (hN : PolyU Γ N)
    (hn : PolyU Γ n) (hδ : PolyU Γ δ) (hg' : Poly Γ g)
    (hj : PolyU Γ j) (ht : PolyU Γ fun i => tg (δ i) (g i)) (hc : Poly Γ fun i => cLow (δ i))
    (hs : PolyU Γ fun i => sketchBatchSize (n i) (3*nZ (δ i) (2*j i)) (tg (δ i) (g i)) (cLow (δ i)))
    (roomBound : PBd Γ fun i => room (δ i) (2*(2*j i)))
    (hb : Poly Γ b) (hD : Poly Γ D) (hT : Poly Γ T) (ho : Poly Γ one) (hx : Poly Γ x) (hB : Poly Γ B) :
    Feas Γ (fun _ => baseAns cs) fun i => smoothTableauCoinTrial (m := m i) (b i) (D i)
      (T i) (one i) (x i) (hg i) (Enumeration.equiv (SST ((2*j i) • ω (δ i) (g i))))
      (Enumeration.equiv (SST (j i • ω (δ i) (g i)))) (B i) := by
  have highRoom : PBd Γ fun i => room (δ i) (2*j i) := roomBound.of_le fun i => room_mono (δ i) (by omega)
  have h2j : PolyU Γ fun i => 2*j i := (Poly.un_const 2).un_mul hj
  let upper := Flags.power hδ hg' h2j.toPoly highRoom fun _ => le_rfl
  let lower := Flags.power hδ hg' hj.toPoly highRoom fun _ => by omega
  let hr := upper.enum.enumCard
  let hu := lower.enum.enumCard
  let er := PolyEnum.fin hr
  let eu := PolyEnum.fin hu
  let e i := Enumeration.equiv (SST ((2*j i) • ω (δ i) (g i)))
  let f i := Enumeration.equiv (SST (j i • ω (δ i) (g i)))
  have P := writeTableRationalMatrix_poly hn ho (er.prod er) (er.prod er)
    (rationalTableauProject_poly hg hδ hg' hj roomBound)
  have lift := rationalTableauFlagLift_poly hg hδ hg' hj highRoom
  have L : Poly Γ fun i => (fun a b => rationalTableauFlagLift (e i) (f i) a.1 a.2 b :
      Matrix (Fin (Enumeration.card (SST (j i • ω (δ i) (g i)))) ×
        Fin (Enumeration.card (SST (j i • ω (δ i) (g i))))) (Fin (Enumeration.card (SST ((2*j i) • ω (δ i) (g i))))) ℚ) := by
    apply Poly.lam (eu.prod eu)
    exact (lift.weaken.app Poly.var.fst).app Poly.var.snd
  have LL := writeTableRationalMatrix_poly hn ho (eu.prod eu) er L
  exact smoothSketchCoinTrial_feas cs hm hN hn hr hu ht hc hs hb hD hT P LL hB
    (tableWrittenWeylMetric_poly hn hδ upper hT ho hx.snd)
    (tableWrittenWeylMetric_poly hn hδ lower hT ho hx.snd)

end PrimeFiltration
