import PrimeFiltration.PeriodWrittenLinear
import PrimeFiltration.PeriodFilteredRoundingMapsCost

namespace PrimeFiltration.OneField

open QL QL.P01 QL.Descent QL.Shape QL.Square QL.Maps Matrix NumberField Module

def writtenEndpointTensor {n r : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (y : Fin r → Fin n → ℚ) (ij : Fin r × Fin r) : Fin n → ℚ :=
  periodProduct T (y ij.1) (y ij.2)

theorem writtenEndpointTensor_poly {Γ : Ctx} {n r : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ} {y : ∀ i, Fin (r i) → Fin (n i) → ℚ}
    (hr : PolyU Γ r) (hT : Poly Γ T) (hy : Poly Γ y) :
    Poly Γ fun i => writtenEndpointTensor (T i) (y i) :=
  let er := PolyEnum.fin hr
  Poly.lam (er.prod er) (periodProduct_poly hT.weaken (hy.weaken.app Poly.var.fst) (hy.weaken.app Poly.var.snd))

/-- All non-top components of the written symmetric tensor must vanish. -/
noncomputable def writtenEndpointPure {n r δ g j : ℕ}
    {hg : g ∈ Set.Ioo 0 δ} (e : Fin r ≃ SST ((2*j) • ω δ g))
    (T : Fin n → Fin n → Fin n → ℚ) (y : Fin r → Fin n → ℚ) : Prop :=
  ∀ a : AlphaEven hg (2*j), a ≠ ⊥ →
    periodRatLinear ((ssMap a.1.R).submatrix (Enumeration.equiv (SST a.1.nu)) (Prod.map e e))
      (writtenEndpointTensor T y) = 0

variable {p n r δ g j : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {E : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ E} {A : Fin n → Finset (ZMod p)}
    [Part3.Apps] [Pow2Rule]

theorem writtenEndpointPure_iff (hz : IsPrimitiveRoot ζ p)
    (pres : IsPeriodPresentation ζ E θ A) (size : ∀ i, (A i).card = finrank E K)
    (U : LatData E (Fin δ)) (hg : g ∈ Set.Ioo 0 δ)
    (e : Fin r ≃ SST ((2*j) • ω δ g)) (y : Fin r → Fin n → ℚ) :
    let T := periodMultiplicationTable p (fun a => (A a).image ZMod.val)
    writtenEndpointPure (hg := hg) e T y ↔ (calculus U hg j).Pure (periodReadTableau θ e y) := by
  classical
  intro T
  let u := periodReadTableau θ e y
  let pairs := Equiv.prodCongr e e
  apply forall_congr'
  intro a
  apply imp_congr_right
  intro _
  let f := Enumeration.equiv (SST a.1.nu)
  let M := (ssMap a.1.R).submatrix f pairs
  let w := writtenEndpointTensor T y
  let B := ssR E a.1.R
  change periodRatLinear M w = 0 ↔ B *ᵥ tensorOfTwo u u = 0
  have wit : (fun k => θ.equivFun.symm (w k)) = tensorOfTwo u u ∘ pairs := by
    funext k
    change θ.equivFun.symm (periodProduct T (y k.1) (y k.2)) =
      θ.equivFun.symm (y (e.symm (e k.1))) * θ.equivFun.symm (y (e.symm (e k.2)))
    rw [decode_periodProduct hz pres size, e.symm_apply_apply, e.symm_apply_apply]
  have formula :
      (fun k => θ.equivFun.symm (periodRatLinear M w k)) =
      (B *ᵥ tensorOfTwo u u) ∘ f := by
    rw [decode_periodRatLinear, wit]
    funext k
    change ((fun l => B (f k) l) ∘ pairs) ⬝ᵥ (tensorOfTwo u u ∘ pairs) = _
    exact periodDot_reindex pairs _ _
  constructor
  · intro h
    rw [h] at formula
    funext k
    have val := congrFun formula (f.symm k)
    change θ.equivFun.symm 0 = (B *ᵥ tensorOfTwo u u) (f (f.symm k)) at val
    change (B *ᵥ tensorOfTwo u u) k = (0 : E)
    simpa only [map_zero, f.apply_symm_apply] using val.symm
  · intro h
    funext k
    apply θ.equivFun.symm.injective
    change θ.equivFun.symm (periodRatLinear M w k) = θ.equivFun.symm (0 : Fin n → ℚ)
    rw [map_zero]
    have hk := congrFun formula k
    change θ.equivFun.symm (periodRatLinear M w k) = (B *ᵥ tensorOfTwo u u) (f k) at hk
    rw [h] at hk
    exact hk

end PrimeFiltration.OneField
