import PrimeFiltration.PeriodImprovementCutTransport

namespace PrimeFiltration.OneField

open QL Matrix NumberField Module

/-- A rational matrix acting on vectors in a presented field. -/
def periodRatLinear {n : ℕ} {I J : Type} [Fintype J]
    (M : Matrix I J ℚ) (x : J → Fin n → ℚ) : I → Fin n → ℚ :=
  fun a k => ∑ j, M a j * x j k

theorem periodRatLinear_poly {Γ : Ctx} {n : Γ.ι → ℕ} {I J : Γ.ι → Type}
    [∀ i, Enc (I i)] [∀ i, Enumeration (I i)] [∀ i, Enc.Injective (I i)]
    [∀ i, Enc (J i)] [∀ i, Enumeration (J i)] [∀ i, Enc.Injective (J i)] [∀ i, Fintype (J i)]
    {M : ∀ i, Matrix (I i) (J i) ℚ} {x : ∀ i, J i → Fin (n i) → ℚ}
    (hn : PolyU Γ n) (hI : PolyEnum Γ I) (hJ : PolyEnum Γ J) (hM : Poly Γ M) (hx : Poly Γ x) :
    Poly Γ fun i => periodRatLinear (M i) (x i) := by
  let Δ := (Γ.all I).all fun j => Fin (n j.1)
  let Δ' := Δ.ext (fun w => J w.1.1) fun _ j => j ∈ Finset.univ
  apply Poly.lam hI
  apply Poly.lam (Γ := Γ.all I) (PolyEnum.fin hn).weaken
  have i : Poly Δ' fun w => w.1.1.2.1 := Poly.var.weaken.weaken
  have k : Poly Δ' fun w => w.1.2.1 := Poly.var.weaken
  have j : Poly Δ' fun w => w.2.1 := Poly.var
  apply Poly.finset_sum (Poly.const (1 : ℚ)) (Poly.finset_univ hJ.weaken.weaken)
  exact ((hM.weaken.weaken.weaken.app i).app j).rat_mul
    ((hx.weaken.weaken.weaken.app j).app k)

theorem decode_periodRatLinear {n : ℕ} {I J E : Type}
    [Fintype J] [Field E] [NumberField E] (θ : Basis (Fin n) ℚ E)
    (M : Matrix I J ℚ) (x : J → Fin n → ℚ) :
    (fun i => θ.equivFun.symm (periodRatLinear M x i)) =
      (M.map Rat.cast) *ᵥ (fun j => θ.equivFun.symm (x j)) := by
  funext i
  have eq : periodRatLinear M x i = ∑ j, M i j • x j := by
    funext k
    simp [periodRatLinear, Pi.smul_apply, smul_eq_mul]
  rw [eq, map_sum]
  simp only [map_smul, Rat.smul_def, mulVec, dotProduct, Matrix.map_apply]

end PrimeFiltration.OneField
