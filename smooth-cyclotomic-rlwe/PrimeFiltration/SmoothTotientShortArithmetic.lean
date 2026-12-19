import PrimeFiltration.SmoothTotientShortField

namespace PrimeFiltration

open QL Matrix Module NumberField

/-- The inclusion matrix for two fields whose bases are already expressed in
the same ambient power basis. -/
noncomputable def subfieldInclusion {n d r : ℕ} (A : Matrix (Fin n) (Fin d) ℚ)
    (B : Matrix (Fin n) (Fin r) ℚ) := pinv B * A

theorem subfieldInclusion_poly {Γ : Ctx} {n d r : Γ.ι → ℕ}
    {A : ∀ i, Matrix (Fin (n i)) (Fin (d i)) ℚ} {B : ∀ i, Matrix (Fin (n i)) (Fin (r i)) ℚ}
    (hn : PolyU Γ n) (hd : PolyU Γ d) (hr : PolyU Γ r) (hA : Poly Γ A) (hB : Poly Γ B) :
    Poly Γ fun i => subfieldInclusion (A i) (B i) :=
  Poly.matrix_mul (QL.Poly.const (1 : ℚ)) (PolyEnum.fin hd) (Poly.pinv (QL.Poly.const (1 : ℚ)) (PolyEnum.fin hr) hB
    (hκ := PolyEnum.fin hn)) hA

theorem subfieldInclusion_spec {K : Type} [Field K] [NumberField K] {n d r : ℕ}
    {F L : IntermediateField ℚ K} (incl : F ≤ L) (b : Basis (Fin n) ℚ K)
    (c : Basis (Fin d) ℚ F) (e : Basis (Fin r) ℚ L) {A : Matrix (Fin n) (Fin d) ℚ}
    {B : Matrix (Fin n) (Fin r) ℚ} (hA : ∀ j, A.col j = b.equivFun (c j : K))
    (hB : ∀ j, B.col j = b.equivFun (e j : K)) (j : Fin d) :
    (subfieldInclusion A B).col j = e.equivFun (IntermediateField.inclusion incl (c j)) := by
  have mat : B = LinearMap.toMatrix e b L.val.toLinearMap := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    exact congrFun (hB j) i
  have act (z : Fin r → ℚ) : B *ᵥ z = b.equivFun (e.equivFun.symm z : K) := by
    have h := L.val.toLinearMap.toMatrix_mulVec_repr e b (e.equivFun.symm z)
    change (LinearMap.toMatrix e b L.val.toLinearMap) *ᵥ e.equivFun (e.equivFun.symm z) =
      b.equivFun (e.equivFun.symm z : K) at h
    simpa only [mat, LinearEquiv.apply_symm_apply] using h
  have inj : Function.Injective B.mulVec := fun x y h =>
    e.equivFun.symm.injective (Subtype.val_injective (b.equivFun.injective ((act x).symm.trans (h.trans (act y)))))
  have eq : A.col j = B *ᵥ e.equivFun (IntermediateField.inclusion incl (c j)) := by
    rw [hA, act, LinearEquiv.symm_apply_apply]; rfl
  rw [subfieldInclusion, col_mul_eq_mulVec_col, eq, mulVec_mulVec, pinv_mul_eq_one inj, one_mulVec]

/-- Index count of the trace periods selected by the written field setup. -/
noncomputable abbrev shortFieldDimension (m n : ℕ) [NeZero m] (gs : List ℕ) :=
  finrank ℚ (Submodule.span ℚ (Set.range (fun j : Fin n =>
    tracePeriod m (fixedProductTable m n gs) (integerBasisColumns (fixedIntegerRows m n gs)) j.val)))

/-- The tables used in a tower reply, all computed from the two exponent lists. -/
noncomputable def shortFieldTables (m n : ℕ) [NeZero m] (low up : List ℕ) :=
  let T := ambientProductTable m n
  let A := (of (shortFieldRows m n low))ᵀ
  let B := (of (shortFieldRows m n up))ᵀ
  (subfieldProductTable T B, subfieldProductTable T A, subfieldInclusion A B)

theorem shortFieldTables_poly {Γ : Ctx} {m n : Γ.ι → ℕ} [∀ i, NeZero (m i)]
    {low up : Γ.ι → List ℕ} (hm : PolyU Γ m) (hn : PolyU Γ n) (hl : Poly Γ low) (hu : Poly Γ up) :
    Poly Γ fun i => shortFieldTables (m i) (n i) (low i) (up i) := by
  let T := ambientProductTable_poly hm hn
  let A : Poly Γ (fun i => (of (shortFieldRows (m i) (n i) (low i)))ᵀ) := Poly.transpose (PolyEnum.fin hn) (shortFieldRows_poly hm hn hl)
  let B : Poly Γ (fun i => (of (shortFieldRows (m i) (n i) (up i)))ᵀ) := Poly.transpose (PolyEnum.fin hn) (shortFieldRows_poly hm hn hu)
  have d : PolyU Γ (fun i => shortFieldDimension (m i) (n i) (low i)) := by
    simpa only [Enumeration.card_eq, Fintype.card_fin, shortFieldDimension] using
      (shortFieldRows_poly hm hn hl).enum_of_fun.enumCard
  have r : PolyU Γ (fun i => shortFieldDimension (m i) (n i) (up i)) := by
    simpa only [Enumeration.card_eq, Fintype.card_fin, shortFieldDimension] using
      (shortFieldRows_poly hm hn hu).enum_of_fun.enumCard
  exact (subfieldProductTable_poly hn r T B).mk ((subfieldProductTable_poly hn d T A).mk
    (subfieldInclusion_poly (A := fun i => (of (shortFieldRows (m i) (n i) (low i)))ᵀ)
      (B := fun i => (of (shortFieldRows (m i) (n i) (up i)))ᵀ) hn d r A B))

/-- On each actual tower edge the computed bases satisfy the archimedean
bound and all three tables refer to those same bases. -/
theorem shortFieldTables_spec {m : ℕ} [NeZero m] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {m} ℚ K] {ζ : K} (root : IsPrimitiveRoot ζ m)
    (low up : List (ZMod m)ˣ) (incl : cyclotomicFixedField K low ≤ cyclotomicFixedField K up) :
    let F := cyclotomicFixedField K low
    let L := cyclotomicFixedField K up
    let n := (root.powerBasis ℚ).dim
    let a := low.map fun u => u.val.val
    let z := up.map fun u => u.val.val
    let data := shortFieldTables m n a z
    ∃ (C : Basis (Fin (shortFieldDimension m n a)) ℤ (𝓞 F))
      (D : Basis (Fin (shortFieldDimension m n z)) ℤ (𝓞 L)),
      let c := C.localizationLocalization ℚ (nonZeroDivisors ℤ) F
      let e := D.localizationLocalization ℚ (nonZeroDivisors ℤ) L
      (∀ j (w : InfinitePlace F), w (c j) ≤ m) ∧ (∀ j (w : InfinitePlace L), w (e j) ≤ m) ∧
      IsMultiplicationTable e data.1 ∧ IsMultiplicationTable c data.2.1 ∧
      ∀ j, data.2.2.col j = e.equivFun (IntermediateField.inclusion incl (c j)) := by
  intro F L n a z data
  obtain ⟨C,hC,sC⟩ := shortFieldRows_spec root low
  obtain ⟨D,hD,sD⟩ := shortFieldRows_spec root up
  refine ⟨C,D,?_⟩
  intro c e
  let b := (root.powerBasis ℚ).basis
  let A := (of (shortFieldRows m n a))ᵀ
  let B := (of (shortFieldRows m n z))ᵀ
  have cs (j) : c j = (C j : F) := Basis.localizationLocalization_apply ..
  have es (j) : e j = (D j : L) := Basis.localizationLocalization_apply ..
  have colC (j) : A.col j = b.equivFun (c j : K) := by rw [cs]; exact (hC j).symm
  have colD (j) : B.col j = b.equivFun (e j : K) := by rw [es]; exact (hD j).symm
  exact ⟨fun j w => cs j ▸ sC j w, fun j w => es j ▸ sD j w,
    subfieldProductTable_correct b e L.val (ambientProductTable_correct root) colD,
    subfieldProductTable_correct b c F.val (ambientProductTable_correct root) colC,
    subfieldInclusion_spec incl b c e colC colD⟩

end PrimeFiltration
