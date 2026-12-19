import SubexponentialFiltration.BinaryNormalize
import SubexponentialFiltration.BinaryInitial
import QL.P01.Major.SpecialShapes

namespace SubexponentialFiltration

open QL QL.P01 QL.Shape PrimeFiltration OneField Matrix Module NumberField
open scoped MatrixOrder

abbrev firstShape : Shape 2 := ω 2 1

noncomputable def firstShapeIndex : Fin (writtenShapeRank firstShape) → Fin 2 :=
  fun j => (SST.oneEquiv (by decide : 0 < (2 : ℕ))) (Enumeration.equiv (SST firstShape) j)

/-- An integral plane form in the input basis, with the original
metric as comparison, written in degree-one tableau order. -/
noncomputable def writtenPlaneSeed {n : ℕ} (x : WrittenLattice n 2)
    (H : WrittenCovariance (n := n) (r := 2)) (s : ℚ) : StoredRow n 1 :=
  cast (congrArg (NormalizedRow n) (one_smul ℕ (ω 2 1)).symm)
    ⟨H.submatrix firstShapeIndex firstShapeIndex,
      s • x.2.submatrix firstShapeIndex firstShapeIndex,s⟩

private theorem firstShape_form_integral {F : Type} [Field F] [NumberField F]
    (U : LatData F (Fin 2)) {G : Matrix (Fin 2) (Fin 2) F}
    (g : U.lat.IsIntegralForm G) :
    let e := SST.oneEquiv (by decide : 0 < (2 : ℕ))
    (U.weyl firstShape).lat.IsIntegralForm (G.submatrix e e) := by
  intro e
  let A : Matrix (Fin 2) (SST firstShape) F := (1 : Matrix _ _ F).submatrix id e
  have mulVec_eq (x : SST firstShape → F) : A *ᵥ x = x ∘ e.symm := by
    ext i
    have eq (j : SST firstShape) : i = e j ↔ j = e.symm i := by
      constructor
      · intro h
        rw [h,e.symm_apply_apply]
      · intro h
        rw [h,e.apply_symm_apply]
    simp [A,mulVec,dotProduct,one_apply,eq]
  have inj : Function.Injective (A *ᵥ ·) := fun _ _ h =>
    e.symm.surjective.injective_comp_right (by simpa only [mulVec_eq] using h)
  have incl (x : SST firstShape → F) (hx : x ∈ (U.weyl firstShape).lat.carrierModule) :
      A *ᵥ x ∈ U.lat.carrierModule := by
    rw [mulVec_eq,← reindex_weylLattice_ω_one (U := U.lat) (by decide : 0 < (2 : ℕ)),
      HermitianLattice.mem_reindex]
    rw [LatData.lat_weyl] at hx
    change (yMat firstShape).map (Int.castRingHom F) *ᵥ x ∈ (weylLattice firstShape U.lat).carrierModule at hx
    have eq : (x ∘ e.symm) ∘ Tab.oneEquiv (by decide : 0 < (2 : ℕ)) = (yMat firstShape).map (Int.castRingHom F) *ᵥ x := by
      funext tab
      have this := yMat_mulVec_apply x ⟨tab,semistandard_ω_one tab⟩
      exact (congrArg x (e.symm_apply_apply _)).trans this.symm
    rwa [eq]
  convert g.pull (M' := (U.weyl firstShape).lat) (A := A) inj incl using 1
  ext
  simp [A,e,mul_apply,one_apply]

set_option maxHeartbeats 1800000 in
theorem writtenPlaneSeed_spec {n : ℕ} {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    (θ : Basis (Fin n) ℚ F) (U : LatData F (Fin 2)) (x : WrittenLattice n 2)
    (enc : IsEncodingOf θ x U.lat) (v₀ : Place F)
    (H : WrittenCovariance (n := n) (r := 2)) (s : ℚ) (sp : 0 < s)
    (int : U.lat.IsIntegralForm (H.map θ.equivFun.symm))
    (le : TotLe (H.map θ.equivFun.symm) (((s/2 : ℚ) : F) • U.T)) :
    let a := writtenPlaneSeed x H s
    (U.weylN (1 • ω 2 1)).IsMajorized (decodeWeylMajorant θ ⟨_,a⟩).2 ∧ a.2.2 = s := by
  let ν := firstShape
  let hs : (1 : ℕ) • ω 2 1 = ν := one_smul ℕ _
  let seed (σ : Shape 2) (h : σ = ν) : NormalizedRow n σ :=
    cast (congrArg (NormalizedRow n) h.symm) ⟨H.submatrix firstShapeIndex firstShapeIndex,
      s • x.2.submatrix firstShapeIndex firstShapeIndex,s⟩
  dsimp only
  change (U.weylN (1 • ω 2 1)).IsMajorized (decodeWeylMajorant θ ⟨_,seed _ hs⟩).2 ∧
    (seed _ hs).2.2 = s
  suffices aux : ∀ σ h, (U.weylN σ).IsMajorized (decodeWeylMajorant θ ⟨σ,seed σ h⟩).2 ∧
      (seed σ h).2.2 = s by exact aux _ hs
  intro σ h
  subst σ
  let e := SST.oneEquiv (by decide : 0 < (2 : ℕ))
  let E := Enumeration.equiv (SST firstShape)
  let W := H.map θ.equivFun.symm
  let A : MForm F (SST firstShape) := (decodeWeylMajorant θ ⟨ν,seed ν rfl⟩).2
  have φ : A.φ = W.submatrix e e := by
    ext i j
    change θ.equivFun.symm (H (e (E (E.symm i))) (e (E (E.symm j)))) =
      θ.equivFun.symm (H (e i) (e j))
    simp only [Equiv.apply_symm_apply]
  have m : (U.weylN ν).T = U.T.submatrix e e := ssForm_ω_one (by decide) _
  have G : A.G = (s : F) • (U.weylN ν).T := by
    rw [m,← primePowerLatDataMetric_eq x U enc v₀]
    ext i j
    change θ.equivFun.symm (s • x.2 (e (E (E.symm i))) (e (E (E.symm j)))) =
      (s : F)*θ.equivFun.symm (x.2 (e i) (e j))
    simp only [Equiv.apply_symm_apply,map_smul,Rat.smul_def]
  have cap (v : Place F) : A.φ.map v ≤ (s/2 : ℝ) • (U.weylN ν).T.map v := by
    rw [φ,m]
    have bound := submatrix_mono (le v) e
    rw [QL.map_ratCast_smul] at bound
    change (W.map v).submatrix e e ≤ _ at bound
    have e₀ : (((s/2 : ℚ) : ℝ) • U.T.map v).submatrix e e =
        (s/2 : ℝ) • (U.T.submatrix e e).map v := by
      ext i j
      simp only [Matrix.submatrix_apply,Matrix.smul_apply,Matrix.map_apply,Rat.cast_div,Rat.cast_ofNat]
    exact bound.trans_eq e₀
  have hInt : (U.weylN ν).toHermitianLattice.IsIntegralForm A.φ := φ ▸ firstShape_form_integral U int
  refine ⟨?_,rfl⟩
  change (U.weylN ν).IsMajorized ⟨A.φ,A.G,s⟩
  rw [G]
  apply NLat.IsMajorized.ofForm hInt cap _ sp
  rw [Fintype.card_congr e,Fintype.card_fin]
  push_cast
  ring_nf
  exact le_rfl

end SubexponentialFiltration
