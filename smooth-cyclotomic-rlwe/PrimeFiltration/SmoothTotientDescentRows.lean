import PrimeFiltration.SmoothTotientHermitianExtension
import QL.Data.ZModule.Subgroup

namespace PrimeFiltration

open QL NumberField Module

/-- Compute integer generators of a term pulled back through its written inclusion matrix. -/
noncomputable def descentRows {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (rows : List (Fin m → ℤ)) : List (Fin n → ℤ) :=
  List.ofFn (zgen ((Submodule.span ℤ {x | x ∈ rows}).comap A.mulVecLin))

theorem descentRows_spec {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (rows : List (Fin m → ℤ)) (x : Fin n → ℤ) :
    x ∈ Submodule.span ℤ {y | y ∈ descentRows A rows} ↔
      A.mulVec x ∈ Submodule.span ℤ {y | y ∈ rows} := by
  unfold descentRows
  rw [span_ofFn_zgen Submodule.FG.of_finite]
  rfl

/-- For any two supplied integral bases, the pullback algorithm returns exactly
the preimage of the represented term, in the original basis coordinates. -/
theorem descentRows_in_bases {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    {n m : ℕ} (b : Basis (Fin n) ℤ X) (c : Basis (Fin m) ℤ Y)
    (f : X →ₗ[ℤ] Y) (rows : List (Fin m → ℤ)) (W : Submodule ℤ Y)
    (represents : ∀ y, c.equivFun y ∈ Submodule.span ℤ {v | v ∈ rows} ↔ y ∈ W) (x : X) :
    let A : Matrix (Fin m) (Fin n) ℤ := fun j i => c.repr (f (b i)) j
    b.equivFun x ∈ Submodule.span ℤ {v | v ∈ descentRows A rows} ↔ f x ∈ W := by
  intro A
  rw [descentRows_spec, ← represents]
  have eq : A.mulVec (b.equivFun x) = c.equivFun (f x) := by
    classical
    have eqA : A = LinearMap.toMatrix b c f := Matrix.ext fun j i => (LinearMap.toMatrix_apply ..).symm
    rw [eqA, b.equivFun_apply, c.equivFun_apply]
    exact f.toMatrix_mulVec_repr b c x
  rw [eq]

/-- Once the inclusion is written, descent of all terms costs a polynomial in the
dimensions and the combined length of the integer matrices and returned chains. -/
theorem descentRows_chain_poly {Γ : Ctx} {n m : Γ.ι → ℕ}
    {A : ∀ i, Matrix (Fin (m i)) (Fin (n i)) ℤ} {chains : ∀ i, List (List (Fin (m i) → ℤ))}
    (hn : PolyU Γ n) (hm : PolyU Γ m) (ha : Poly Γ A) (hc : Poly Γ chains) :
    Poly Γ fun i => (chains i).map (descentRows (A i)) := by
  apply hc.list_map
  unfold descentRows
  apply Poly.zgen_list
  apply Poly.int_comap_mulVecLin (PolyEnum.fin hn.weaken) ha.weaken
  apply Poly.zspan_list (Poly.pi_zero (PolyEnum.fin hm.weaken) (Poly.const 0)) Poly.var

end PrimeFiltration
