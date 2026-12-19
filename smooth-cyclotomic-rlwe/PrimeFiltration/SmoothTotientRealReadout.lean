import PrimeFiltration.TableModificationChain
import PrimeFiltration.SmoothTotientRealInput

namespace PrimeFiltration

open QL QL.P01 Matrix Module NumberField OneField

/-- Express the pseudo-basis generators in the caller's integer basis. -/
noncomputable def realRecodeReadoutMatrix {n r k : ℕ}
    (T : Fin n → Fin n → Fin n → ℚ) (R : Matrix (Fin r) (Fin r) (Fin n → ℚ))
    (X : Fin k → Fin r → Fin n → ℚ) (v : WrittenLattice n r) :
    Matrix (Fin k) (Fin (r*n)) ℤ :=
  (of fun j => intSolve X (periodFrameMap T R (periodParentRows v j)))ᵀ

theorem realRecodeReadoutMatrix_poly {Γ : Ctx} {n r k : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {R : ∀ i, Matrix (Fin (r i)) (Fin (r i)) (Fin (n i) → ℚ)}
    {X : ∀ i, Fin (k i) → Fin (r i) → Fin (n i) → ℚ} {v : ∀ i, WrittenLattice (n i) (r i)}
    (hn : PolyU Γ n) (hr : PolyU Γ r) (hk : PolyU Γ k) (hT : Poly Γ T) (hR : Poly Γ R)
    (hX : Poly Γ X) (hv : Poly Γ v) :
    Poly Γ fun i => realRecodeReadoutMatrix (T i) (R i) (X i) (v i) := by
  let e := PolyEnum.fin (hr.un_mul hn)
  have rows : Poly Γ fun i => Matrix.of fun j => intSolve (X i) (periodFrameMap (T i) (R i) (periodParentRows (v i) j)) := by
    apply Poly.lam e
    exact Poly.intSolve hX.weaken (periodFrameMap_poly hn.weaken hr.weaken hT.weaken hR.weaken
      ((periodParentRows_poly hn hr hv).weaken.app Poly.var))
  exact Poly.transpose (PolyEnum.fin hk) rows e

/-- Apply the integral coordinate change to every output generator. -/
def realRecodeReadout {k d : ℕ} (A : Matrix (Fin k) (Fin d) ℤ) (out : List (List (List ℤ))) :
    List (List (Fin k → ℤ)) :=
  out.map fun rows => rows.map fun row => A *ᵥ (fun j => row.getD j.val 0)

theorem realRecodeReadout_poly {Γ : Ctx} {k d : Γ.ι → ℕ} {A : ∀ i, Matrix (Fin (k i)) (Fin (d i)) ℤ}
    {out : Γ.ι → List (List (List ℤ))} (hd : PolyU Γ d) (hA : Poly Γ A) (hout : Poly Γ out) :
    Poly Γ fun i => realRecodeReadout (A i) (out i) := by
  apply hout.list_map
  apply Poly.var.list_map
  apply Poly.mulVec (QL.Poly.const (1 : ℤ)) hA.weaken.weaken
  apply Poly.lam (PolyEnum.fin hd).weaken.weaken
  exact Poly.var.weaken.list_getD Poly.var.fin_val (QL.Poly.const 0)

private theorem rowVector_in_frame {n r : ℕ} {F : Type} [Field F] [NumberField F]
    (θ : Basis (Fin n) ℚ F) (v : WrittenLattice n r) (row : List ℤ) :
    rowVector θ v row = periodReadTableau θ (Equiv.refl _)
      (latticePoint (periodParentRows v) (fun j => row.getD j.val 0)) := by
  classical
  have read (a : Fin r) (b : Fin n) :
      periodReadTableau θ (Equiv.refl (Fin r)) (periodParentRows v (finProdFinEquiv (a,b))) =
        Pi.single a (idealVector θ v a b) := by
    ext j
    by_cases h : j = a
    · subst j
      simp [periodParentRows,periodReadTableau,idealVector]
    · simp [periodParentRows,periodReadTableau,h]
  change _ = periodReadTableau θ (Equiv.refl _) (∑ j : Fin (r*n), row.getD j.val 0 • periodParentRows v j)
  rw [map_sum, ← (finProdFinEquiv (m := r) (n := n)).sum_comp]
  ext i
  simp only [rowVector, Fintype.sum_prod_type, map_zsmul, Finset.sum_apply, Pi.smul_apply, read]
  rw [Finset.sum_eq_single i]
  · apply Finset.sum_congr rfl
    intro j _
    have index : (finProdFinEquiv (i,j)).val = (i : ℕ)*n+j := by
      change (j : ℕ) + n * (i : ℕ) = _
      ac_rfl
    rw [Pi.single_eq_same, index]
  · intro l _ hl
    exact Finset.sum_eq_zero fun j _ => by rw [Pi.single_eq_of_ne hl.symm,smul_zero]
  · simp

set_option maxHeartbeats 2600000 in
/-- A certified filtration in the recoded pseudo-basis transfers to the
same ordered terms, with integer coordinates in the original basis. -/
theorem realRecodeReadout_correct {n r k : ℕ} {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    {θ : Basis (Fin n) ℚ F} {T : Fin n → Fin n → Fin n → ℚ} (hT : IsMultiplicationTable θ T)
    (U : HermitianLattice F (Fin r)) (b : Basis (Fin k) ℤ (U.carrierModule.restrictScalars ℤ))
    (X : Fin k → Fin r → Fin n → ℚ)
    (cols : ∀ j, periodReadTableau θ (Equiv.refl (Fin r)) (X j) = (b j).val)
    (R : Matrix (Fin r) (Fin r) (Fin n → ℚ)) (inj : Function.Injective (R.map θ.equivFun.symm).mulVec)
    (v : WrittenLattice n r) (enc : IsEncodingOf θ v (U.pull (R.map θ.equivFun.symm) inj))
    (out : List (List (List ℤ))) (cert : IsFiltrationOver θ v (U.pull (R.map θ.equivFun.symm) inj) out) :
    ∃ chain : List {W : U.Saturated // U.IsTerm W},
      chain.Pairwise (· < ·) ∧ (∀ W, W ∈ chain) ∧
      List.Forall₂ (fun rows (W : {V : U.Saturated // U.IsTerm V}) => ∀ z,
        z ∈ Submodule.span ℤ {t | t ∈ rows} ↔ (b.equivFun.symm z).val ∈ W.val.val)
        (realRecodeReadout (realRecodeReadoutMatrix T R X v) out) chain := by
  classical
  let read := periodReadTableau θ (Equiv.refl (Fin r))
  let B := R.map θ.equivFun.symm
  let M := U.pull B inj
  let A := realRecodeReadoutMatrix T R X v
  obtain ⟨iso, image⟩ := periodFrame_degreeIso U inj
  have terms (Z : M.Saturated) : M.IsTerm Z ↔ U.IsTerm (iso Z) := by
    change M.degree.IsTerm Z ↔ U.degree.IsTerm (iso Z)
    rw [Degree.isTerm_iff_lt, Degree.isTerm_iff_lt, iso.muMaxOn_eq, iso.muMinOn_eq, iso.map_bot, iso.map_top]
  have basisImage (z : Fin k → ℤ) : read (latticePoint X z) = (b.equivFun.symm z).val := by
    rw [Basis.equivFun_symm_apply]
    change read (∑ j, z j • X j) = _
    simp only [map_sum, map_zsmul, Submodule.coe_sum, Submodule.coe_smul_of_tower]
    exact Finset.sum_congr rfl fun j _ => congrArg (z j • ·) (cols j)
  have carrier : (Submodule.span ℤ (Set.range X)).map read = U.carrierModule.restrictScalars ℤ := by
    rw [Submodule.map_span, ← Set.range_comp, Function.comp_def]
    change Submodule.span ℤ (Set.range fun j => periodReadTableau θ (Equiv.refl _) (X j)) = _
    rw [funext cols]
    have span := congrArg (Submodule.map (U.carrierModule.restrictScalars ℤ).subtype) b.span_eq
    simpa only [Submodule.map_span, ← Set.range_comp, Function.comp_def, Submodule.map_top,
      Submodule.range_subtype, Submodule.subtype_apply] using span
  have parent (j : Fin (r*n)) : read (periodParentRows v j) ∈ M.carrierModule := by
    apply (enc.2.1 _).2
    intro i
    let ij := (finProdFinEquiv (m := r) (n := n)).symm j
    by_cases e : i = ij.1
    · subst i
      exact Submodule.subset_span ⟨ij.2, by simp [read, periodParentRows, ij, periodReadTableau, idealVector]⟩
    · have z : read (periodParentRows v j) i = 0 := by
        have raw : periodParentRows v j i = 0 := Pi.single_eq_of_ne e _
        change θ.equivFun.symm (periodParentRows v j i) = 0
        rw [raw, map_zero]
      rw [z]
      exact Submodule.zero_mem _
  have Aeq (j : Fin (r*n)) : read (latticePoint X (A.col j)) = B *ᵥ read (periodParentRows v j) := by
    let y := periodFrameMap T R (periodParentRows v j)
    have decode : read y = B *ᵥ read (periodParentRows v j) :=
      periodFrameMap_decode_of_table hT R _
    have inside : read y ∈ U.carrierModule := decode ▸ parent j
    have mem : y ∈ Submodule.span ℤ (Set.range X) := by
      have h : read y ∈ (Submodule.span ℤ (Set.range X)).map read := carrier.symm ▸ inside
      obtain ⟨z,hz,e⟩ := h
      exact (periodReadTableau_injective θ (Equiv.refl _) e : z = y) ▸ hz
    change read (latticePoint X (intSolve X y)) = _
    rw [latticePoint_intSolve mem]
    exact decode
  have rowImage (row : List ℤ) : (b.equivFun.symm (A *ᵥ fun j => row.getD j.val 0)).val =
      B *ᵥ rowVector θ v row := by
    rw [← basisImage, rowVector_in_frame]
    let c : Fin (r*n) → ℤ := fun j => row.getD j.val 0
    have coords : A *ᵥ c = ∑ j, c j • A.col j := by
      funext i
      simp [mulVec, dotProduct, Matrix.col, mul_comm]
    change read (latticePoint X (A *ᵥ c)) = B *ᵥ read (latticePoint (periodParentRows v) c)
    rw [coords]
    change (read.comp (Fintype.linearCombination ℤ X)) (∑ j, c j • A.col j) =
      (B.mulVecLin.restrictScalars ℤ).comp read (∑ j, c j • periodParentRows v j)
    simp only [map_sum,map_zsmul,LinearMap.comp_apply]
    apply Finset.sum_congr rfl
    intro j _
    exact congrArg (c j • ·) (Aeq j)
  obtain ⟨chain, generates, ordered, complete⟩ := cert
  let send (Z : {V : M.Saturated // M.IsTerm V}) : {V : U.Saturated // U.IsTerm V} :=
    ⟨iso Z.val, (terms _).mp Z.property⟩
  have aligned : ∃ list : List {Z : M.Saturated // M.IsTerm Z}, list.map Subtype.val = chain := by
    refine ⟨chain.attach.map (fun Z => ⟨Z.val,isTerm_iff_library.mp ((complete _).mp Z.property)⟩), ?_⟩
    rw [List.map_map]
    exact List.attach_map_subtype_val chain
  obtain ⟨list, original⟩ := aligned
  refine ⟨list.map send, ?_, ?_, ?_⟩
  · rw [List.pairwise_map]
    have order := original.symm ▸ ordered
    rw [List.pairwise_map] at order
    exact order.imp (fun h => iso.lt_iff_lt.mpr h)
  · intro Z
    obtain ⟨Y, eq⟩ := iso.exists_eq (w := Z.val) bot_le le_top
    have term : M.IsTerm Y := (terms Y).mpr (eq.symm ▸ Z.property)
    have mem := (complete Y).mpr (isTerm_iff_library.mpr term)
    rw [← original] at mem
    obtain ⟨Y', hY', e⟩ := List.mem_map.mp mem
    exact List.mem_map.mpr ⟨Y', hY', Subtype.ext ((congrArg iso e).trans eq)⟩
  · rw [← original] at generates
    have lift := List.forall₂_map_right_iff.mp generates
    apply List.forall₂_map_left_iff.mpr
    apply List.forall₂_map_right_iff.mpr
    apply lift.imp
    intro rows Z h z
    let f := (U.carrierModule.restrictScalars ℤ).subtype.comp b.equivFun.symm.toLinearMap
    let S := Submodule.span ℤ {t | t ∈ rows.map fun row => A *ᵥ fun j => row.getD j.val 0}
    have f_inj : Function.Injective f := Subtype.val_injective.comp b.equivFun.symm.injective
    have mapped : S.map f = (iso Z.val).val.restrictScalars ℤ := by
      rw [image]
      change S.map f = (Z.val.val.restrictScalars ℤ).map (B.mulVecLin.restrictScalars ℤ)
      rw [show Z.val.val.restrictScalars ℤ = Submodule.span ℤ {t | t ∈ rows.map (rowVector θ v)} from h]
      rw [Submodule.map_span, Submodule.map_span]
      congr 1
      ext x
      constructor
      · rintro ⟨t, ht, rfl⟩
        obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp ht
        refine ⟨_, List.mem_map.mpr ⟨row,hrow,rfl⟩, ?_⟩
        exact (rowImage row).symm
      · rintro ⟨t, ht, rfl⟩
        obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp ht
        exact ⟨_, List.mem_map.mpr ⟨row,hrow,rfl⟩, rowImage row⟩
    change z ∈ S ↔ f z ∈ (iso Z.val).val.restrictScalars ℤ
    rw [← mapped]
    exact ⟨fun mem => ⟨z,mem,rfl⟩, fun ⟨w,mem,e⟩ => f_inj e ▸ mem⟩

end PrimeFiltration
