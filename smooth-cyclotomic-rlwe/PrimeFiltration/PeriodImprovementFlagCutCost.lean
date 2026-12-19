import PrimeFiltration.PeriodImprovementFlagCut
import PrimeFiltration.PeriodImprovementFlagRatiosCost

namespace PrimeFiltration.OneField

open QL QL.Shape QL.Maps Matrix

variable {Γ : Ctx} {n δ g m : Γ.ι → ℕ}

set_option maxHeartbeats 1300000 in
theorem writtenFlagCut_poly (flags : Flags Γ fun i => m i • ω (δ i) (g i))
    (hn : PolyU Γ n) (hg : Poly Γ g)
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {X : ∀ i, Submodule ℤ (Fin (δ i) → Fin (n i) → ℚ)}
    {ξ : ∀ i, IndexSubset (δ i) (g i) → Fin (n i) → ℚ}
    (hT : Poly Γ T) (hX : Poly Γ X) (fg : ∀ i, (X i).FG) (hξ : Poly Γ ξ) :
    Poly Γ fun i => writtenFlagCut (T i) (X i) (ξ i) := by
  let H i := IndexSubset (δ i) (g i)
  let R i := IndexSubset (δ i) (g i + 1)
  let d := PolyEnum.fin flags.rank
  let l := (flags.col hg).enum
  let r := (flags.col hg.nat_succ).enum
  let P i := R i × Fin (δ i)
  let M i : Matrix (P i) (H i) ℚ := Matrix.of fun a b => (shuffle {a.2} b.1 a.1.1 : ℚ)
  let Δ := Γ.all fun i => P i × H i
  have a : Poly Δ fun q => q.2.1.1 := Poly.var.fst
  have b : Poly Δ fun q => q.2.1.2 := Poly.var.snd
  have sign : Poly Δ fun q => shuffle {q.2.1.1.2} q.2.1.2.1 q.2.1.1.1.1 :=
    Poly.shuffle (Poly.finset_singleton a.snd) b.val a.fst.val
  have matrix : Poly Γ M := Poly.matrix_ext (r.prod d) l sign.rat_intCast
  have applyM := periodRatLinear_poly hn (r.prod d) l matrix hξ
  let Ω := Γ.all fun i => Fin (δ i) → Fin (n i) → ℚ
  let Ω' := Ω.all fun i => R i.1
  have cur : Poly Ω' fun w => w.2.1 := Poly.var
  have eqn : Poly Ω' fun w => writtenFlagWedge (ξ w.1.1) w.2.1 := by
    apply Poly.lam d.weaken.weaken
    exact applyM.weaken.weaken.weaken.app (cur.weaken.mk Poly.var)
  have dot := periodDotProduct_poly hn.weaken.weaken flags.rank.weaken.weaken hT.weaken.weaken
    eqn (show Poly Ω' fun w => w.1.2.1 from Poly.var.weaken)
  have mapping : Poly Ω fun w => writtenFlagEquation (T w.1) (ξ w.1) w.2.1 := by
    apply Poly.lam r.weaken
    exact dot.congr fun w => (periodWrittenDot_apply _ _ _).symm
  have z : Poly Γ fun i => (0 : Fin (n i) → ℚ) := Poly.lam (PolyEnum.fin hn) (Poly.const 0)
  exact Poly.zinf_ker (Poly.lam r z.weaken) hX mapping fg (Poly.lam d z.weaken)

end PrimeFiltration.OneField
