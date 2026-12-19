import PrimeFiltration.PeriodTowerFormReply
import PrimeFiltration.PeriodRelativeLiftWrittenCost

namespace PrimeFiltration.OneField

open QL Matrix Module NumberField

/-- Transport the child's integral form and evaluate the doubled lift in
the upper period basis. -/
noncomputable def periodTowerFormWrite {n m d : ℕ}
    (T : Fin m → Fin m → Fin m → ℚ) (U : Fin n → Fin n → Fin n → ℚ)
    (E : Matrix (Fin m) (Fin n) ℚ) (P : Matrix (Fin (d*n)) (Fin m) ℚ)
    (counts : Fin m → ℕ) (R H : Matrix (Fin (2*d)) (Fin (2*d)) (Fin n → ℚ)) :
    Matrix (Fin 2) (Fin 2) (Fin m → ℚ) :=
  periodRelativeLiftWritten T U E P counts (periodWrittenFormUnpull U R H)

theorem periodTowerFormWrite_poly {Γ : Ctx} {n m d : Γ.ι → ℕ}
    {T : ∀ i, Fin (m i) → Fin (m i) → Fin (m i) → ℚ}
    {U : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {E : ∀ i, Matrix (Fin (m i)) (Fin (n i)) ℚ}
    {P : ∀ i, Matrix (Fin (d i*n i)) (Fin (m i)) ℚ}
    {counts : ∀ i, Fin (m i) → ℕ}
    {R H : ∀ i, Matrix (Fin (2*d i)) (Fin (2*d i)) (Fin (n i) → ℚ)}
    (hn : PolyU Γ n) (hm : PolyU Γ m) (hd : PolyU Γ d) (hT : Poly Γ T) (hU : Poly Γ U)
    (hE : Poly Γ E) (hP : Poly Γ P) (hc : Poly Γ counts) (hR : Poly Γ R) (hH : Poly Γ H) :
    Poly Γ fun i => periodTowerFormWrite (T i) (U i) (E i) (P i) (counts i) (R i) (H i) :=
  periodRelativeLiftWritten_poly hn hm hd hT hU hE hP hc
    (periodWrittenFormUnpull_poly hn ((Poly.un_const 2).un_mul hd) hU hR hH)

variable {p n m d : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K}
    {F L : IntermediateField ℚ K}
    {α : Basis (Fin n) ℚ F} {β : Basis (Fin m) ℚ L}
    {A : Fin n → Finset (ZMod p)} {B : Fin m → Finset (ZMod p)}

theorem periodTowerFormWrite_spec (hz : IsPrimitiveRoot ζ p) (incl : F ≤ L)
    (hA : IsPeriodPresentation ζ F α A) (hB : IsPeriodPresentation ζ L β B)
    (sA : ∀ i, (A i).card = finrank F K) (sB : ∀ i, (B i).card = finrank L K)
    (ids : Fin d → Fin m) (R H : Matrix (Fin (2*d)) (Fin (2*d)) (Fin n → ℚ))
    (inj : Function.Injective (R.map α.equivFun.symm).mulVec) :
    letI : Algebra F L := (IntermediateField.inclusion incl).toRingHom.toAlgebra
    ∀ (b : Basis (Fin d) F L), (∀ j, b j = β (ids j)) →
      let T := periodMultiplicationTable p (fun k => (B k).image ZMod.val)
      let U := periodMultiplicationTable p (fun k => (A k).image ZMod.val)
      let E := periodInclusionMatrix p (fun k => (A k).image ZMod.val) (fun k => (B k).image ZMod.val)
      let P := periodRelativeFrameInv (periodRelativeBlocks T E) ids
      let I := (R.map α.equivFun.symm)⁻¹
      (periodTowerFormWrite T U E P (fun i => (B i).card) R H).map β.equivFun.symm =
        (2 : L) • periodRelativeLiftForm (periodRelativePlaneBasis b) β p (Iᵀ * (H.map α.equivFun.symm * I)) := by
  intro b sel T U E P I
  let : Algebra F L := (IntermediateField.inclusion incl).toRingHom.toAlgebra
  have h := periodRelativeLiftWritten_spec hz incl hA hB sA sB ids (periodWrittenFormUnpull U R H) b sel
  change (periodTowerFormWrite T U E P (fun i => (B i).card) R H).map β.equivFun.symm =
    (2 : L) • periodRelativeLiftForm (periodRelativePlaneBasis b) β p
      ((periodWrittenFormUnpull U R H).map α.equivFun.symm) at h
  rw [h,periodWrittenFormUnpull_spec hz hA sA R H inj]

end PrimeFiltration.OneField
