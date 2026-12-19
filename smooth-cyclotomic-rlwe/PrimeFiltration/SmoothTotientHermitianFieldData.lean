import PrimeFiltration.SmoothTotientRealFieldSetup
import PrimeFiltration.SmoothTotientCMFieldSetup
import QL.Algo.Num.AKS.Check

namespace PrimeFiltration

open QL Module NumberField Matrix

/-- Both subgroup presentations used by the reduction, including the real field supplied to the solver. -/
noncomputable def hermitianFieldData (m M : ℕ) [NeZero m] [NeZero M] (gs : List ℕ) :=
  let N := M.totient
  let hs := cmFieldSetup m M m.totient N gs
  let rows := fixedIntegerRows M N hs
  (hs,cmRealFieldSetup M N (List.ofFn (integerBasisColumns rows).col))

theorem hermitianFieldData_poly {Γ : Ctx} {m M : Γ.ι → ℕ} [∀ i, NeZero (m i)] [∀ i, NeZero (M i)]
    {gs : Γ.ι → List ℕ} (hm : PolyU Γ m) (hM : PolyU Γ M) (hg : Poly Γ gs) :
    Poly Γ fun i => hermitianFieldData (m i) (M i) (gs i) := by
  let n := Poly.un_totient hm
  let N := Poly.un_totient hM
  let hs := cmFieldSetup_poly hm hM n N hg
  let rows := fixedIntegerRows_poly hM N hs
  let A := integerBasisColumns_poly N rows
  exact hs.mk (cmRealFieldSetup_poly hM N ((Poly.transpose (PolyEnum.fin rows.un_length) A).ofFn_fun))

set_option maxHeartbeats 2400000 in
theorem hermitianFieldData_spec {m M : ℕ} [NeZero m] [NeZero M] (div : m ∣ M) (four : 4 ∣ M)
    {K Ω : Type} [Field K] [NumberField K] [IsCyclotomicExtension {m} ℚ K]
    [Field Ω] [NumberField Ω] [IsCyclotomicExtension {M} ℚ Ω]
    {ζ : K} {ξ : Ω} (root : IsPrimitiveRoot ζ m) (top : IsPrimitiveRoot ξ M) (gs : List (ZMod m)ˣ) :
    let F := cyclotomicFixedField K gs
    let j := ξ^(M/4)
    let data := hermitianFieldData m M (gs.map fun g => g.val.val)
    ∃ (f : K →ₐ[ℚ] Ω) (hs rs : List (ZMod M)ˣ),
      f ζ = ξ^(M/m) ∧ (hs.map (fun g => g.val.val),rs.map (fun g => g.val.val)) = data ∧
      let L := cyclotomicFixedField Ω hs
      L = (IntermediateField.adjoin (F.map f) {j}).restrictScalars ℚ ∧ IsCMField L ∧
      cyclotomicFixedField Ω rs = (L.val.comp (IsScalarTower.toAlgHom ℚ (maximalRealSubfield L) L)).fieldRange := by
  intro F j data
  obtain ⟨prim,f,hs,hf,encoded,field⟩ := cmFieldSetup_spec div four root top gs
  let H := cyclotomicFixedField Ω hs
  have mem : j ∈ H := by
    apply (congrArg (fun S : IntermediateField ℚ Ω => j ∈ S) field).mpr
    exact IntermediateField.subset_adjoin (F.map f) {j} (Set.mem_singleton j)
  let u : H := ⟨j,mem⟩
  have rootH : IsPrimitiveRoot u 4 := IsPrimitiveRoot.of_map_of_injective (f := H.val.toMonoidHom) prim H.val.injective
  let : IsAbelianGalois ℚ Ω := IsCyclotomicExtension.isAbelianGalois {M} ℚ Ω
  let : IsAbelianGalois ℚ H := IsAbelianGalois.tower_bot ℚ H Ω
  let : IsCMField H := isCMField_of_primitive_fourth_root rootH
  let : IsCMField Ω := isCMField_of_primitive_fourth_root prim
  obtain ⟨C,cols⟩ := fixedIntegerRows_basis top hs
  let c := C.localizationLocalization ℚ (nonZeroDivisors ℤ) H
  obtain ⟨rs,write,real⟩ := cmRealFieldSetup_spec top c H.val
  refine ⟨f,hs,rs,hf,?_,field,inferInstanceAs (IsCMField H),real⟩
  have n := (root.powerBasis ℚ).finrank.symm.trans (IsCyclotomicExtension.Rat.finrank m K)
  have N := (top.powerBasis ℚ).finrank.symm.trans (IsCyclotomicExtension.Rat.finrank M Ω)
  dsimp only [data,hermitianFieldData]
  rw [← n,← N,← encoded,write]
  congr 3
  funext i
  change (top.powerBasis ℚ).basis.equivFun (c i : Ω) = _
  rw [show c i = (C i : H) from Basis.localizationLocalization_apply ..]
  exact (cols i).symm

end PrimeFiltration
