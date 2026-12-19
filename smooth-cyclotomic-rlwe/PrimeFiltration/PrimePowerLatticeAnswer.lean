import PrimeFiltration.PrimePowerResidueRows
import PrimeFiltration.PeriodLatticeSamplerAnswer

namespace PrimeFiltration

open QL Matrix Module NumberField OneField

def primePowerLatticeIdentity {n r : ℕ} (T : Fin n → Fin n → Fin n → ℚ) : Matrix (Fin r) (Fin r) (Fin n → ℚ) :=
  of fun u v i => if u = v then (primePowerUnitRow T i : ℚ) else 0

theorem primePowerLatticeIdentity_poly {Γ : Ctx} {n r : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    (hn : PolyU Γ n) (hr : PolyU Γ r) (hT : Poly Γ T) :
    Poly Γ fun i => (primePowerLatticeIdentity (T i) : Matrix (Fin (r i)) (Fin (r i)) (Fin (n i) → ℚ)) := by
  let er := PolyEnum.fin hr
  apply Poly.lam er
  apply Poly.lam er.weaken
  apply Poly.lam (PolyEnum.fin hn).weaken.weaken
  simp only [primePowerLatticeIdentity, of_apply]
  have one := primePowerUnitRow_poly hn hT
  exact Poly.ite' (Poly.eq Poly.var.weaken.weaken Poly.var.weaken)
    (one.weaken.weaken.weaken.app Poly.var).rat_intCast (Poly.const 0)

/-- Recover the field-coordinate functional from the oracle's integral
normalized trace coordinates. -/
noncomputable def primePowerLatticeAnswer {n r D : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (E : Fin D → Fin r → Fin n → ℚ) (y : Fin D → ℤ) : Fin r → Fin n → ℚ :=
  let z := (periodLatticeTrGram T E (primePowerLatticeIdentity T))⁻¹ *ᵥ fun j => (y j : ℚ)
  fun u a => ∑ j, z j * E j u a

theorem primePowerLatticeAnswer_poly {Γ : Ctx} {n r D : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {E : ∀ i, Fin (D i) → Fin (r i) → Fin (n i) → ℚ} {y : ∀ i, Fin (D i) → ℤ}
    (hn : PolyU Γ n) (hr : PolyU Γ r) (hD : PolyU Γ D)
    (hT : Poly Γ T) (hE : Poly Γ E) (hy : Poly Γ y) :
    Poly Γ fun i => primePowerLatticeAnswer (T i) (E i) (y i) := by
  let ed := PolyEnum.fin hD
  have yq : Poly Γ fun i j => (y i j : ℚ) := by
    apply Poly.lam ed
    exact (hy.weaken.app Poly.var).rat_intCast
  have gram := periodLatticeTrGram_poly hn hr hD hT hE (primePowerLatticeIdentity_poly hn hr hT)
  have z := Poly.mulVec (Poly.const (1 : ℚ)) gram.matrix_inv yq
  apply Poly.lam (PolyEnum.fin hr)
  apply Poly.lam (PolyEnum.fin hn).weaken
  apply Poly.finset_sum (Poly.const (1 : ℚ)) (Poly.finset_univ ed.weaken.weaken)
  exact (z.weaken.weaken.weaken.app Poly.var).rat_mul
    (((hE.weaken.weaken.weaken.app Poly.var).app Poly.var.weaken.weaken).app Poly.var.weaken)

theorem primePowerLatticeAnswer_eq {n r D : ℕ} {F : Type} [Field F] [NumberField F]
    {θ : Basis (Fin n) ℚ F} {T : Fin n → Fin n → Fin n → ℚ} (hT : IsMultiplicationTable θ T)
    (hOne : θ.equivFun.symm (fun i => (primePowerUnitRow T i : ℚ)) = 1)
    (E : Fin D → Fin r → Fin n → ℚ) (y : Fin D → ℤ) :
    (fun u => θ.equivFun.symm (primePowerLatticeAnswer T E y u)) =
      ofCoordsOn (fun j u => θ.equivFun.symm (E j u)) y := by
  let e (j : Fin D) (u : Fin r) := θ.equivFun.symm (E j u)
  have gram : periodLatticeTrGram T E (primePowerLatticeIdentity T) = trGram 1 e := by
    rw [periodLatticeTrGram_eq_of_table hT]
    congr 1
    ext u v
    by_cases h : u = v
    · subst v
      simp [primePowerLatticeIdentity, hOne]
    · simp [primePowerLatticeIdentity, h]
  funext u
  unfold primePowerLatticeAnswer ofCoordsOn
  rw [gram]
  let z := (trGram 1 e)⁻¹ *ᵥ fun j => (y j : ℚ)
  change θ.equivFun.symm (fun a => ∑ j, z j * E j u a) = (∑ j, z j • e j) u
  have expansion : (fun a => ∑ j, z j * E j u a) = ∑ j, z j • E j u := by
    funext a
    simp
  rw [expansion, map_sum]
  simp [e]

end PrimeFiltration
