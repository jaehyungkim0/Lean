import PrimeFiltration.SmoothTotientFieldGenerators
import PrimeFiltration.SmoothTotientWrittenHermitian

namespace PrimeFiltration

open QL NumberField Module

/-- Real parts of a rational basis generate the maximal real subfield of a CM field. -/
theorem cmRealParts_generate {L K : Type} [Field L] [NumberField L] [IsCMField L]
    [Field K] [Algebra ℚ K] {d : ℕ} (c : Basis (Fin d) ℚ L) (f : L →ₐ[ℚ] K) :
    let e := f.comp (IsScalarTower.toAlgHom ℚ (maximalRealSubfield L) L)
    IntermediateField.adjoin ℚ (Set.range fun j => f (cmRealCoord (c j) : L)) = e.fieldRange := by
  intro e
  let E := maximalRealSubfield L
  let g := (1/2 : ℚ) • ((Algebra.trace E L).restrictScalars ℚ)
  have real (x : L) : g x = cmRealCoord x := by
    rw [cmRealCoord_eq_half_trace]
    change (1/2 : ℚ) • Algebra.trace E L x = _
    simp [E,Algebra.smul_def,div_eq_inv_mul]
  have onto : Function.Surjective g := by
    intro x
    refine ⟨(x : L), ?_⟩
    rw [real]
    apply Subtype.ext
    change ((x : L) + NumberField.IsCMField.complexConj L (x : L))/2 = _
    rw [NumberField.IsCMField.complexConj_apply_eq_self]
    ring
  let S := IntermediateField.adjoin ℚ (Set.range fun j => f (cmRealCoord (c j) : L))
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    exact fun _ ⟨j,h⟩ => ⟨cmRealCoord (c j),h⟩
  rintro x ⟨z,rfl⟩
  obtain ⟨w,rfl⟩ := onto z
  let h := e.toLinearMap.comp g
  have expand := congrArg h (c.sum_repr w)
  change h w ∈ S.toSubalgebra.toSubmodule
  rw [← expand,map_sum]
  apply Submodule.sum_mem
  intro j _
  rw [map_smul]
  apply Submodule.smul_mem
  change e (g (c j)) ∈ S
  rw [real]
  exact IntermediateField.subset_adjoin _ _ ⟨j,rfl⟩

/-- Compute exponents for the maximal real subfield by stabilizing the real parts of a CM basis. -/
noncomputable def cmRealFieldSetup (M n : ℕ) [NeZero M] (basisRows : List (Fin n → ℚ)) :=
  fieldStabilizer M n (basisRows.map (ambientRealPart M n))

theorem cmRealFieldSetup_poly {Γ : Ctx} {M n : Γ.ι → ℕ} [∀ i, NeZero (M i)]
    {rows : ∀ i, List (Fin (n i) → ℚ)} (hM : PolyU Γ M) (hn : PolyU Γ n) (hr : Poly Γ rows) :
    Poly Γ fun i => cmRealFieldSetup (M i) (n i) (rows i) :=
  fieldStabilizer_poly hM hn (hr.list_map (ambientRealPart_poly hM.weaken hn.weaken Poly.var))

theorem cmRealFieldSetup_spec {M : ℕ} [NeZero M] {L K : Type} [Field L] [NumberField L] [IsCMField L]
    [Field K] [NumberField K] [IsCMField K] [IsCyclotomicExtension {M} ℚ K]
    {ζ : K} (root : IsPrimitiveRoot ζ M) {d : ℕ} (c : Basis (Fin d) ℚ L) (f : L →ₐ[ℚ] K) :
    let b := root.powerBasis ℚ
    let e := f.comp (IsScalarTower.toAlgHom ℚ (maximalRealSubfield L) L)
    ∃ gs : List (ZMod M)ˣ, gs.map (fun g => g.val.val) =
      cmRealFieldSetup M b.dim (List.ofFn fun j => b.basis.equivFun (f (c j))) ∧
      cyclotomicFixedField K gs = e.fieldRange := by
  intro b e
  let x (j : Fin d) := f (cmRealCoord (c j) : L)
  obtain ⟨gs,encoded,field⟩ := fieldStabilizer_spec root (List.ofFn x)
  refine ⟨gs,?_,?_⟩
  · rw [encoded,cmRealFieldSetup,List.map_ofFn,List.map_ofFn]
    congr 2
    funext j
    exact (congrArg Prod.fst (ambientParts_correct root f 1 (c j))).symm
  · have h : {a | a ∈ List.ofFn x} = Set.range x := by ext; simp
    rw [field,h]
    exact cmRealParts_generate c f

end PrimeFiltration
