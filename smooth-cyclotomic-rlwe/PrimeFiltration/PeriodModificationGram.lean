import PrimeFiltration.PeriodFieldArithmetic

namespace PrimeFiltration.OneField

open QL QL.P01 Matrix Module NumberField

/-- Multiply two matrices in written field coordinates. -/
def periodFieldMatMul {n d : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (A B : Matrix (Fin d) (Fin d) (Fin n → ℚ)) : Matrix (Fin d) (Fin d) (Fin n → ℚ) :=
  of fun i j => ∑ a, periodProduct T (A i a) (B a j)

theorem periodFieldMatMul_poly {Γ : Ctx} {n d : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {A B : ∀ i, Matrix (Fin (d i)) (Fin (d i)) (Fin (n i) → ℚ)}
    (hn : PolyU Γ n) (hd : PolyU Γ d) (hT : Poly Γ T) (hA : Poly Γ A) (hB : Poly Γ B) :
    Poly Γ fun i => periodFieldMatMul (T i) (A i) (B i) := by
  let en := PolyEnum.fin hn
  let ed := PolyEnum.fin hd
  apply Poly.lam ed
  apply Poly.lam ed.weaken
  apply Poly.lam en.weaken.weaken
  let D := ((Γ.all fun i => Fin (d i)).all fun u => Fin (d u.1)).all fun u => Fin (n u.1.1)
  let f (u : D.ι) (a : Fin (d u.1.1.1)) :=
    periodProduct (T u.1.1.1) (A u.1.1.1 u.1.1.2.1 a) (B u.1.1.1 a u.1.2.1) u.2.1
  have h : Poly D fun u => ∑ a, f u a := by
    apply Poly.finset_sum (Poly.const (1 : ℚ)) (Poly.finset_univ ed.weaken.weaken.weaken)
    let E := D.ext (fun u => Fin (d u.1.1.1)) fun _ a => a ∈ Finset.univ
    have row : Poly E fun v => v.1.1.1.2.1 := Poly.var.weaken.weaken.weaken
    have col : Poly E fun v => v.1.1.2.1 := Poly.var.weaken.weaken
    have a : Poly E fun v => v.2.1 := Poly.var
    exact (periodProduct_poly hT.weaken.weaken.weaken.weaken
      ((hA.weaken.weaken.weaken.weaken.app row).app a)
      ((hB.weaken.weaken.weaken.weaken.app a).app col)).app Poly.var.weaken
  exact h.congr fun _ => by simp only [f, periodFieldMatMul, Matrix.of_apply, Finset.sum_apply]

variable {p n d : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ F} {A : Fin n → Finset (ZMod p)}

theorem periodFieldMatMul_decode (hz : IsPrimitiveRoot ζ p)
    (pres : IsPeriodPresentation ζ F θ A) (size : ∀ i, (A i).card = finrank F K)
    (B C : Matrix (Fin d) (Fin d) (Fin n → ℚ)) :
    let T := periodMultiplicationTable p (fun j => (A j).image ZMod.val)
    (periodFieldMatMul T B C).map θ.equivFun.symm =
      B.map θ.equivFun.symm * C.map θ.equivFun.symm := by
  intro T
  apply Matrix.ext
  intro i j
  simp only [periodFieldMatMul, Matrix.map_apply, Matrix.of_apply, map_sum, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun a _ => decode_periodProduct hz pres size (B i a) (C a j)

end PrimeFiltration.OneField
