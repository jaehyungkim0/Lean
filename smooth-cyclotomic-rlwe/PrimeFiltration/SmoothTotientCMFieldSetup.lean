import PrimeFiltration.SmoothTotientShortArithmetic
import PrimeFiltration.SmoothTotientFieldGenerators
import PrimeFiltration.SmoothTotientConductorMap

namespace PrimeFiltration

open QL Module NumberField Matrix

/-- Compute the subgroup fixing the image of the input field and the chosen fourth root. -/
noncomputable def cmFieldSetup (m M n N : ℕ) [NeZero m] [NeZero M] (gs : List ℕ) :=
  let rows := shortFieldRows m n gs
  let A := conductorMatrix M N n (M/m)
  fieldStabilizer M N (reducedPower M N (M/4) :: List.ofFn fun j => A *ᵥ rows j)

theorem cmFieldSetup_poly {Γ : Ctx} {m M n N : Γ.ι → ℕ} [∀ i, NeZero (m i)] [∀ i, NeZero (M i)]
    {gs : Γ.ι → List ℕ} (hm : PolyU Γ m) (hM : PolyU Γ M) (hn : PolyU Γ n) (hN : PolyU Γ N)
    (hg : Poly Γ gs) : Poly Γ fun i => cmFieldSetup (m i) (M i) (n i) (N i) (gs i) := by
  let rows := shortFieldRows_poly hm hn hg
  let A := conductorMatrix_poly hM hN hn (hM.toPoly.nat_div hm.toPoly)
  apply fieldStabilizer_poly hM hN
  apply (reducedPower_poly hM hN (hM.toPoly.nat_div (QL.Poly.const 4))).cons
  exact (Poly.lam rows.enum_of_fun (Poly.mulVec (QL.Poly.const (1:ℚ)) A.weaken (rows.weaken.app Poly.var))).ofFn_fun

theorem cmFieldSetup_spec {m M : ℕ} [NeZero m] [NeZero M] (div : m ∣ M) (four : 4 ∣ M)
    {K L : Type} [Field K] [NumberField K] [IsCyclotomicExtension {m} ℚ K]
    [Field L] [NumberField L] [IsCyclotomicExtension {M} ℚ L]
    {ζ : K} {ξ : L} (root : IsPrimitiveRoot ζ m) (top : IsPrimitiveRoot ξ M) (gs : List (ZMod m)ˣ) :
    let F := cyclotomicFixedField K gs
    let j := ξ^(M/4)
    IsPrimitiveRoot j 4 ∧ ∃ (f : K →ₐ[ℚ] L) (hs : List (ZMod M)ˣ),
      f ζ = ξ^(M/m) ∧ hs.map (fun g => g.val.val) =
        cmFieldSetup m M (root.powerBasis ℚ).dim (top.powerBasis ℚ).dim (gs.map fun g => g.val.val) ∧
      cyclotomicFixedField L hs = (IntermediateField.adjoin (F.map f) {j}).restrictScalars ℚ := by
  intro F j
  have pos : M/4 ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (NeZero.pos M) four) (by decide)).ne'
  have prim : IsPrimitiveRoot j 4 := by
    have h : M = 4*(M/4) := (Nat.mul_div_cancel' four).symm
    have prim := top.pow_of_dvd pos (show M/4 ∣ M from ⟨4,by rw [mul_comm]; exact h⟩)
    rwa [show M / (M / 4) = 4 from by nth_rw 1 [h]; exact Nat.mul_div_cancel _ (Nat.pos_of_ne_zero pos)] at prim
  obtain ⟨f,hf,mat⟩ := conductorMatrix_spec div root top
  obtain ⟨C,cols,_⟩ := shortFieldRows_spec root gs
  let c := C.localizationLocalization ℚ (nonZeroDivisors ℤ) F
  let b := (top.powerBasis ℚ).basis
  let ys := fun i => f (c i : K)
  obtain ⟨hs,write,field⟩ := fieldStabilizer_spec top (j :: List.ofFn ys)
  refine ⟨prim,f,hs,hf,?_,?_⟩
  · rw [write,cmFieldSetup,List.map_cons,List.map_ofFn]
    congr 2
    · symm
      apply reducedPower_correct top
      intro i
      rw [PowerBasis.basis_eq_pow, top.powerBasis_gen ℚ]
    · congr 1
      funext i
      rw [← cols i,mat]
      change b.equivFun (f (c i : K)) = _
      rw [show c i = (C i : F) from Basis.localizationLocalization_apply ..]
  · let S := F.map f
    have gen : IntermediateField.adjoin ℚ (Set.range ys) = S := by
      apply le_antisymm
      · apply IntermediateField.adjoin_le_iff.mpr
        exact fun _ ⟨i,h⟩ => ⟨c i,(c i).property,h⟩
      · rintro _ ⟨x,hx,rfl⟩
        let V := IntermediateField.adjoin ℚ (Set.range ys)
        let X : F := ⟨x,hx⟩
        let g := (f.comp F.val).toLinearMap
        change g X ∈ V.toSubalgebra.toSubmodule
        rw [← c.sum_repr X, map_sum]
        apply Submodule.sum_mem
        intro i _
        rw [map_smul]
        exact Submodule.smul_mem _ _ (IntermediateField.subset_adjoin _ _ ⟨i,rfl⟩)
    have eq : {x | x ∈ j :: List.ofFn ys} = Set.range ys ∪ {j} := by ext; simp
    rw [field,eq,IntermediateField.adjoin_union,gen,IntermediateField.restrictScalars_adjoin_eq_sup]

end PrimeFiltration
