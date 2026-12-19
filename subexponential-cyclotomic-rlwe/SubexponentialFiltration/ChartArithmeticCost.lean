import SubexponentialFiltration.ReconstructionCost
import SubexponentialFiltration.ValueHorizon
import SubexponentialFiltration.RootTowerCost
import PrimeFiltration.PeriodFiltrationRowsCost
import PrimeFiltration.PeriodLatticeSamplerWrite

namespace SubexponentialFiltration

open QL QL.P01 PrimeFiltration OneField Matrix

theorem minorInverseCap_poly {Γ : Ctx} {d : Γ.ι → ℕ} {G : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℚ}
    (hd : PolyU Γ d) (hG : Poly Γ G) : Poly Γ fun i => minorInverseCap (G i) := by
  unfold minorInverseCap
  refine (QL.Poly.const (1 : ℕ)).nat_add (Poly.finset_sum_nat (Poly.finset_univ (PolyEnum.fin hd)) ?_)
  exact (((hG.matrix_inv.weaken.app Poly.var).app Poly.var).rat_num).int_natAbs

theorem writtenMinorHeight_poly {Γ : Ctx} {n m : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ} {x : ∀ i, WrittenLattice (n i) 2}
    (hn : PolyU Γ n) (hm : Poly Γ m) (hT : Poly Γ T) (hx : Poly Γ x) :
    Poly Γ fun i => writtenMinorHeight (m i) (T i) (x i) := by
  let two : PolyU Γ fun _ => 2 := Poly.un_const 2
  let hd := two.un_mul hn
  let gram := periodLatticeTrGram_poly hn two hd hT (periodParentRows_poly hn two hx) hx.snd
  let inv := minorInverseCap_poly hd gram
  exact (((hn.toPoly.nat_mul inv).nat_add (.const 1)).nat_pow hn).nat_mul ((hm.nat_add (.const 1)).nat_pow hn)

theorem valueCommonDen_poly {Γ : Ctx} {n : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ} {x : ∀ i, WrittenLattice (n i) 2}
    (hn : PolyU Γ n) (hT : Poly Γ T) (hx : Poly Γ x) :
    Poly Γ fun i => valueCommonDen (T i) (x i) := by
  let two : PolyU Γ fun _ => 2 := Poly.un_const 2
  let en := PolyEnum.fin hn
  let ed := PolyEnum.fin (two.un_mul hn)
  let et := ed.prod (ed.prod en)
  unfold valueCommonDen valuePairCoord
  refine Poly.finset_prod_nat (Poly.finset_univ et) ?_
  let Δ := Γ.ext (fun i => Fin (2*n i) × Fin (2*n i) × Fin (n i)) (fun _ a => a ∈ Finset.univ)
  have idx : Poly Δ (fun i => i.2.1) := Poly.var
  let row := periodParentRows_poly hn two hx
  have right := row.weaken.app idx.snd.fst
  have met : Poly Δ (fun i => fun u => periodDotProduct (T i.1) ((x i.1).2 u) (periodParentRows (x i.1) i.2.1.2.1)) := by
    apply Poly.lam (PolyEnum.fin two.weaken)
    exact periodDotProduct_poly hn.weaken.weaken two.weaken.weaken hT.weaken.weaken
      (hx.snd.weaken.weaken.app Poly.var) right.weaken
  exact ((periodDotProduct_poly hn.weaken two.weaken hT.weaken (row.weaken.app idx.fst) met).app idx.snd.snd).rat_den

theorem valueHorizon_poly {Γ : Ctx} {n : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ} {x : ∀ i, WrittenLattice (n i) 2}
    (hn : PolyU Γ n) (hT : Poly Γ T) (hx : Poly Γ x) :
    PolyU Γ fun i => valueHorizon (T i) (x i) :=
  ((Poly.un_const 256).un_mul hn).un_mul
    (((QL.Poly.const (2 : ℕ)).nat_mul (valueCommonDen_poly hn hT hx)).un_log2.un_succ)

end SubexponentialFiltration
