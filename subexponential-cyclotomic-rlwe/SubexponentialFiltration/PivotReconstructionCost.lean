import SubexponentialFiltration.ContinuedFractionCost
import SubexponentialFiltration.PivotCost

namespace SubexponentialFiltration

open QL Matrix

theorem fitsResidue_poly {Γ : Ctx} {z m H : Γ.ι → ℤ} {x : Γ.ι → ℚ}
    (hz : Poly Γ z) (hm : Poly Γ m) (hH : Poly Γ H) (hx : Poly Γ x) :
    Poly Γ fun i => FitsResidue (z i) (m i) (H i) (x i) := by
  let num := hx.rat_num
  let den := hx.rat_den.int_natCast
  exact (num.int_abs.int_le hH).and' ((den.int_le hH).and' (hm.int_dvd ((hz.int_mul den).int_sub num)))

theorem recoverResidue_poly {Γ : Ctx} {j : Γ.ι → ℕ} {z m H : Γ.ι → ℤ}
    (hj : PolyU Γ j) (hz : Poly Γ z) (hm : Poly Γ m) (hH : Poly Γ H) :
    Poly Γ fun i => recoverResidue (j i) (z i) (m i) (H i) := by
  let l (i : Γ.ι) := List.range (j i)
  let Δ := Γ.ext (fun _ => ℕ) fun i k => k ∈ l i
  have index : PolyU Δ (fun i => i.2.1) := PolyU.of_bd Poly.var
    (hj.bd.weaken.of_le fun i => (List.mem_range.mp i.2.2).le)
  let q := hz.rat_intCast.rat_div hm.rat_intCast
  let approx := ratConvergent_poly q.weaken index
  let candidate (i : Γ.ι) (k : ℕ) := ((z i : ℚ)/m i-ratConvergent ((z i : ℚ)/m i) k)*m i
  have hCandidate : Poly Δ (fun i => candidate i.1 i.2.1) :=
    (q.weaken.rat_sub approx).rat_mul hm.weaken.rat_intCast
  have candidates := (Poly.list_range hj).list_map (f := candidate) hCandidate
  exact candidates.list_find? (fitsResidue_poly hz.weaken hm.weaken hH.weaken Poly.var).decide

set_option maxHeartbeats 1500000 in
theorem reconstructPivotRows_poly {Γ : Ctx} {u d q H : Γ.ι → ℕ} {z : ∀ i, Matrix (Fin (u i)) (Fin (d i)) ℤ}
    (hu : PolyU Γ u) (hd : PolyU Γ d) (hq : Poly Γ q) (hH : Poly Γ H) (hz : Poly Γ z) :
    Poly Γ fun i => reconstructPivotRows (q i) (H i) (z i) := by
  let fuel (i : Γ.ι) := 2*((q i).log2+1)+1
  have hf : PolyU Γ fuel := ((Poly.un_const 2).un_mul hq.un_log2.un_succ).un_succ
  let w (i : Γ.ι) (a : Fin (u i)) (b : Fin (d i)) := recoverResidue (fuel i) (z i a b) (q i) (H i)
  let Ω := (Γ.all fun i => Fin (u i)).all fun i => Fin (d i.1)
  let Δ := Γ.all fun i => Fin (u i)
  have iv : Poly Δ (fun i => i.2.1) := Poly.var
  have row : Poly Δ (fun i => (z i.1).row i.2.1) := hz.rows.weaken.app iv
  have v : Poly Ω (fun i => z i.1.1 i.1.2.1 i.2.1) := row.weaken.app Poly.var
  have hw : Poly Ω (fun i => w i.1.1 i.1.2.1 i.2.1) :=
    recoverResidue_poly hf.weaken.weaken v hq.weaken.weaken.int_natCast hH.weaken.weaken.int_natCast
  have all : Poly Γ (fun i => (List.finRange (u i)).all (fun a =>
      (List.finRange (d i)).all (fun b => (w i a b).isSome))) := by
    have checkRow : Poly Δ (fun i => (List.finRange (d i.1)).all (fun b => (w i.1 i.2.1 b).isSome)) :=
      (Poly.list_finRange hd.weaken).list_all (hw.option_isSome.extMono (fun _ _ _ => trivial))
    exact (Poly.list_finRange hu).list_all (checkRow.extMono (fun _ _ _ => trivial))
  have m : Poly Γ (fun i => Matrix.of fun a b => (w i a b).getD 0) :=
    Poly.matrix_of (Poly.lam (PolyEnum.fin hu) (Poly.lam (PolyEnum.fin hd.weaken) (hw.option_getD (QL.Poly.const 0))))
  unfold reconstructPivotRows
  exact Poly.ite' all.eq_true m.some Poly.none

theorem recoverIntegralLine_poly {Γ : Ctx} {u d p q H : Γ.ι → ℕ} [∀ i, Fact (p i).Prime]
    {X : ∀ i, Submodule ℤ (Fin (d i+1) → ℤ)}
    (hu : PolyU Γ u) (hd : PolyU Γ d) (hp : Poly Γ p) (hq : Poly Γ q) (hH : Poly Γ H) (hX : Poly Γ X) :
    Poly Γ fun i => recoverIntegralLine (u := u i) (p i) (q i) (H i) (X i) := by
  let e := PolyEnum.fin hd.un_succ
  have basis : Poly Γ (fun i => writtenIntegralLifts (X i)) := Poly.matrix_of (hX.rankBasis e)
  have reduce : Poly Γ (fun i => (writtenIntegralLifts (X i)).map (Int.castRingHom (ZMod (p i)))) :=
    basis.matrix_map (φ := fun i (z : ℤ) => (z : ZMod (p i))) (hp.weaken.zmod_intCast Poly.var)
  have piv := residuePivotColumns_poly hd hu hp reduce.rows.ofFn_fun
  unfold recoverIntegralLine
  refine piv.option_bind ?_
  exact reconstructPivotRows_poly hu.weaken hd.weaken.un_succ hq.weaken hH.weaken
    (pivotUnits_poly hd.weaken.un_succ hu.weaken hX.weaken Poly.var)

end SubexponentialFiltration
