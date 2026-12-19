import PrimeFiltration.SmoothTotientSubfieldTable

namespace PrimeFiltration

open QL Module Matrix NumberField

/-- Columns are the computed integral rows in the ambient power coordinates. -/
def integerBasisColumns {n : ℕ} (rows : List (Fin n → ℤ)) : Matrix (Fin n) (Fin rows.length) ℚ :=
  of fun i j => (rows.get j i : ℚ)

theorem integerBasisColumns_poly {Γ : Ctx} {n : Γ.ι → ℕ} {rows : ∀ i, List (Fin (n i) → ℤ)}
    (hn : PolyU Γ n) (hr : Poly Γ rows) : Poly Γ fun i => integerBasisColumns (rows i) := by
  apply Poly.lam (PolyEnum.fin hn)
  apply Poly.lam (PolyEnum.fin hr.un_length).weaken
  exact ((hr.weaken.weaken.list_get_apply Poly.var).app Poly.var.weaken).rat_intCast

/-- The computed columns are simultaneously an integral basis and a rational
basis of the specified intermediate field. -/
theorem fixedIntegerRows_basis {m : ℕ} [NeZero m] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {m} ℚ K] {ζ : K} (root : IsPrimitiveRoot ζ m)
    (gens : List (ZMod m)ˣ) :
    let F := cyclotomicFixedField K gens
    let b := root.powerBasis ℚ
    let rows := fixedIntegerRows m b.dim (gens.map fun g => g.val.val)
    ∃ B : Basis (Fin rows.length) ℤ (𝓞 F), ∀ j,
      (integerBasisColumns rows).col j = b.basis.equivFun (((B j : 𝓞 F) : F) : K) := by
  let F := cyclotomicFixedField K gens
  let b := root.powerBasis ℚ
  let gs := gens.map fun g : (ZMod m)ˣ => g.val.val
  let X := LinearMap.ker (fixedEquations m b.dim gs)
  let rows := List.ofFn (zgen X)
  have span : Submodule.span ℤ {z | z ∈ rows} = X := span_ofFn_zgen .of_finite
  let castZ := LinearMap.pi fun j : Fin b.dim => (Algebra.linearMap ℤ ℚ).comp (LinearMap.proj j)
  let read := (b.basis.equivFun.symm.toLinearMap.restrictScalars ℤ).comp castZ
  have atZ (z : Fin b.dim → ℤ) : b.basis.equivFun (read z) = fun j => (z j : ℚ) :=
    b.basis.equivFun.apply_symm_apply _
  have into (z : X) : IsIntegral ℤ (read z.val) ∧ read z.val ∈ F := by
    apply (fixedIntegerRows_ringOfIntegers root gens _).mpr
    exact ⟨z.val, span.symm ▸ z.property, atZ _⟩
  let f : X →ₗ[ℤ] 𝓞 F := {
    toFun := fun z =>
      ⟨⟨read z.val, (into z).2⟩, (isIntegral_algebraMap_iff (B := K)).mp (into z).1⟩
    map_add' := fun z w => Subtype.ext (Subtype.ext (read.map_add z.val w.val))
    map_smul' := fun r z => Subtype.ext (Subtype.ext (read.map_smul r z.val)) }
  have bij : Function.Bijective f := by
    constructor
    · intro z w h
      have eq : read z.val = read w.val := congrArg (fun t : 𝓞 F => ((t : F) : K)) h
      have coords := congrArg b.basis.equivFun eq
      rw [atZ, atZ] at coords
      exact Subtype.ext (funext fun j => Int.cast_injective (α := ℚ) (congrFun coords j))
    · intro y
      obtain ⟨z, hz, eq⟩ := (fixedIntegerRows_ringOfIntegers root gens ((y : F) : K)).mp
        ⟨(isIntegral_algebraMap_iff (B := K)).mpr y.property, (y : F).property⟩
      refine ⟨⟨z, span ▸ hz⟩, Subtype.ext (Subtype.ext ?_)⟩
      exact b.basis.equivFun.injective ((atZ z).trans eq.symm)
  let e := LinearEquiv.ofBijective f bij
  let hb := isBasis_zgen (X := X) Submodule.FG.of_finite
  let c := (Basis.span hb.indep).map (LinearEquiv.ofEq _ _ hb.spannedLattice_eq)
  let B := (c.map e).reindex (finCongr (List.length_ofFn (f := zgen X)).symm)
  refine ⟨B, ?_⟩
  intro j
  change Fin rows.length at j
  let k := j.cast (List.length_ofFn (f := zgen X))
  have coord : ((c k : X) : Fin b.dim → ℤ) = zgen X k := by
    change ((Basis.span hb.indep k : Submodule.span ℤ (Set.range (zgen X))) : Fin b.dim → ℤ) = _
    exact Basis.coe_span_apply hb.indep k
  have gen : B j = e (c k) := by
    exact (Basis.reindex_apply ..).trans (Basis.map_apply ..)
  change (integerBasisColumns rows).col j = b.basis.equivFun ((B j : F) : K)
  rw [gen]
  change _ = b.basis.equivFun (read (c k).val)
  rw [atZ, coord]
  funext i
  simp only [integerBasisColumns, rows, Matrix.col, List.get_ofFn]
  rfl

/-- Multiplication table derived from the conductor and the input list of exponents. -/
noncomputable def fixedProductTable (m n : ℕ) [NeZero m] (exponents : List ℕ) :=
  subfieldProductTable (ambientProductTable m n) (integerBasisColumns (fixedIntegerRows m n exponents))

theorem fixedProductTable_poly {Γ : Ctx} {m n : Γ.ι → ℕ} [∀ i, NeZero (m i)]
    {gs : Γ.ι → List ℕ} (hm : PolyU Γ m) (hn : PolyU Γ n) (hgs : Poly Γ gs) :
    Poly Γ fun i => fixedProductTable (m i) (n i) (gs i) := by
  let rows := fixedIntegerRows_poly hm hn hgs
  exact subfieldProductTable_poly hn rows.un_length (ambientProductTable_poly hm hn)
    (integerBasisColumns_poly hn rows)

theorem fixedProductTable_correct {m : ℕ} [NeZero m] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {m} ℚ K] {ζ : K} (root : IsPrimitiveRoot ζ m)
    (gens : List (ZMod m)ˣ) :
    let F := cyclotomicFixedField K gens
    let b := root.powerBasis ℚ
    let gs := gens.map fun g => g.val.val
    ∃ B : Basis (Fin (fixedIntegerRows m b.dim gs).length) ℤ (𝓞 F),
      IsMultiplicationTable (B.localizationLocalization ℚ (nonZeroDivisors ℤ) F)
        (fixedProductTable m b.dim gs) := by
  obtain ⟨B, cols⟩ := fixedIntegerRows_basis root gens
  refine ⟨B, subfieldProductTable_correct (root.powerBasis ℚ).basis _ (cyclotomicFixedField K gens).val
    (ambientProductTable_correct root) ?_⟩
  intro j
  rw [Basis.localizationLocalization_apply]
  exact cols j

end PrimeFiltration
