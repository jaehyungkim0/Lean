import PrimeFiltration.PeriodFieldArithmetic

namespace PrimeFiltration.OneField
open QL Matrix Module NumberField

/-- Pull back a written form by a rational matrix without field multiplication. -/
def periodRationalPullback {n d r : ℕ} (G : Matrix (Fin d) (Fin d) (Fin n → ℚ))
    (Q R : Matrix (Fin d) (Fin r) ℚ) : Matrix (Fin r) (Fin r) (Fin n → ℚ) :=
  fun a b => ∑ i, ∑ j, (Q i a * R j b) • G i j

theorem periodRationalPullback_poly {Γ : Ctx} {n d r : Γ.ι → ℕ}
    {G : ∀ i, Matrix (Fin (d i)) (Fin (d i)) (Fin (n i) → ℚ)}
    {Q R : ∀ i, Matrix (Fin (d i)) (Fin (r i)) ℚ}
    (hn : PolyEnum Γ fun i => Fin (n i)) (hd : PolyEnum Γ fun i => Fin (d i))
    (hr : PolyEnum Γ fun i => Fin (r i)) (hG : Poly Γ G)
    (hQ : Poly Γ Q) (hR : Poly Γ R) :
    Poly Γ fun i => periodRationalPullback (G i) (Q i) (R i) := by
  apply Poly.lam hr
  apply Poly.lam hr.weaken
  apply Poly.lam hn.weaken.weaken
  simp only [periodRationalPullback, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  let Δ := ((Γ.all fun i => Fin (r i)).all fun u => Fin (r u.1)).all fun u => Fin (n u.1.1)
  let Δ' := Δ.all fun u => Fin (d u.1.1.1)
  let Δ'' := Δ'.all fun u => Fin (d u.1.1.1.1)
  have a : Poly Δ'' fun u => u.1.1.1.1.2.1 := Poly.var.weaken.weaken.weaken.weaken
  have b : Poly Δ'' fun u => u.1.1.1.2.1 := Poly.var.weaken.weaken.weaken
  have t : Poly Δ'' fun u => u.1.1.2.1 := Poly.var.weaken.weaken
  have i : Poly Δ'' fun u => u.1.2.1 := Poly.var.weaken
  have j : Poly Δ'' fun u => u.2.1 := Poly.var
  have q := (hQ.weaken.weaken.weaken.weaken.weaken.app i).app a
  have r := (hR.weaken.weaken.weaken.weaken.weaken.app j).app b
  have g := ((hG.weaken.weaken.weaken.weaken.weaken.app i).app j).app t
  have term := (q.rat_mul r).rat_mul g
  let f (u : Δ.ι) (i j : Fin (d u.1.1.1)) :=
    (Q u.1.1.1 i u.1.1.2.1 * R u.1.1.1 j u.1.2.1) * G u.1.1.1 i j u.2.1
  have inner : Poly Δ' (fun u => ∑ j, f u.1 u.2.1 j) :=
    Poly.finset_sum (Γ := Δ') (f := fun u j => f u.1 u.2.1 j) (Poly.const (1 : ℚ))
      (Poly.finset_univ hd.weaken.weaken.weaken.weaken) term.ofAll
  exact Poly.finset_sum (Γ := Δ) (f := fun u i => ∑ j, f u i j) (Poly.const (1 : ℚ))
    (Poly.finset_univ hd.weaken.weaken.weaken) inner.ofAll

theorem periodRationalPullback_eq {E : Type} [Field E] [NumberField E] {n d r : ℕ}
    (θ : Basis (Fin n) ℚ E) (G : Matrix (Fin d) (Fin d) (Fin n → ℚ))
    (Q R : Matrix (Fin d) (Fin r) ℚ) :
    (periodRationalPullback G Q R).map θ.equivFun.symm =
      (Q.map (Rat.cast : ℚ → E))ᵀ * G.map θ.equivFun.symm * R.map (Rat.cast : ℚ → E) := by
  ext a b
  simp only [map_apply, periodRationalPullback, map_sum, map_smul, Rat.smul_def, Rat.cast_mul]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

end PrimeFiltration.OneField
