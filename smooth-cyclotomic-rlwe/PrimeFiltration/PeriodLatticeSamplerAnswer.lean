import PrimeFiltration.PeriodLatticeSamplerWrite
import PrimeFiltration.PeriodSharpLatticeBasis

namespace PrimeFiltration.OneField
open QL RankOne Matrix Module NumberField

private def periodLatticeIdentity {n r : ℕ} : Matrix (Fin r) (Fin r) (Fin n → ℚ) :=
  of fun u v _ => if u = v then -1 else 0

private theorem periodLatticeIdentity_poly {Γ : Ctx} {n r : Γ.ι → ℕ}
    (hn : PolyU Γ n) (hr : PolyU Γ r) :
    Poly Γ fun i => (periodLatticeIdentity : Matrix (Fin (r i)) (Fin (r i)) (Fin (n i) → ℚ)) := by
  let er := PolyEnum.fin hr
  apply Poly.lam er
  apply Poly.lam er.weaken
  apply Poly.lam (PolyEnum.fin hn).weaken.weaken
  simp only [periodLatticeIdentity, of_apply]
  exact Poly.ite' (Poly.eq Poly.var.weaken.weaken Poly.var.weaken) (Poly.const (-1 : ℚ)) (Poly.const 0)

/-- Recover the field-coordinate functional from the oracle's integral
normalized trace coordinates. -/
noncomputable def periodLatticeAnswer {n r D : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (E : Fin D → Fin r → Fin n → ℚ) (y : Fin D → ℤ) : Fin r → Fin n → ℚ :=
  let z := (periodLatticeTrGram T E periodLatticeIdentity)⁻¹ *ᵥ fun j => (y j : ℚ)
  fun u a => ∑ j, z j * E j u a

theorem periodLatticeAnswer_poly {Γ : Ctx} {n r D : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {E : ∀ i, Fin (D i) → Fin (r i) → Fin (n i) → ℚ} {y : ∀ i, Fin (D i) → ℤ}
    (hn : PolyU Γ n) (hr : PolyU Γ r) (hD : PolyU Γ D)
    (hT : Poly Γ T) (hE : Poly Γ E) (hy : Poly Γ y) :
    Poly Γ fun i => periodLatticeAnswer (T i) (E i) (y i) := by
  let ed := PolyEnum.fin hD
  have yq : Poly Γ fun i j => (y i j : ℚ) := by
    apply Poly.lam ed
    exact (hy.weaken.app Poly.var).rat_intCast
  have gram := periodLatticeTrGram_poly hn hr hD hT hE (periodLatticeIdentity_poly hn hr)
  have z := Poly.mulVec (Poly.const (1 : ℚ)) gram.matrix_inv yq
  apply Poly.lam (PolyEnum.fin hr)
  apply Poly.lam (PolyEnum.fin hn).weaken
  apply Poly.finset_sum (Poly.const (1 : ℚ)) (Poly.finset_univ ed.weaken.weaken)
  exact (z.weaken.weaken.weaken.app Poly.var).rat_mul
    (((hE.weaken.weaken.weaken.app Poly.var).app Poly.var.weaken.weaken).app Poly.var.weaken)

variable {p n r D : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ F} {A : Fin n → Finset (ZMod p)}

theorem periodLatticeAnswer_eq (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ F θ A)
    (size : ∀ i, (A i).card = finrank F K) (E : Fin D → Fin r → Fin n → ℚ) (y : Fin D → ℤ) :
    let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
    (fun u => θ.equivFun.symm (periodLatticeAnswer T E y u)) =
      ofCoordsOn (fun j u => θ.equivFun.symm (E j u)) y := by
  let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
  let e (j : Fin D) (u : Fin r) := θ.equivFun.symm (E j u)
  have gram : periodLatticeTrGram T E periodLatticeIdentity = trGram 1 e := by
    rw [periodLatticeTrGram_eq hz pres size]
    congr 1
    ext u v
    by_cases h : u = v
    · subst v
      simp [periodLatticeIdentity, decode_periodOne hz pres]
    · simp [periodLatticeIdentity, h]
  funext u
  unfold periodLatticeAnswer ofCoordsOn
  rw [gram]
  let z := (trGram 1 e)⁻¹ *ᵥ fun j => (y j : ℚ)
  change θ.equivFun.symm (fun a => ∑ j, z j * E j u a) = (∑ j, z j • e j) u
  have expansion : (fun a => ∑ j, z j * E j u a) = ∑ j, z j • E j u := by
    funext a
    simp
  rw [expansion, map_sum]
  simp [e]

end PrimeFiltration.OneField
