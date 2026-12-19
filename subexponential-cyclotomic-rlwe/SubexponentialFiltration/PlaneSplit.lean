import SubexponentialFiltration.PlaneRecode
import SubexponentialFiltration.WrittenParentBasis

namespace SubexponentialFiltration

open QL QL.P01 PrimeFiltration OneField Matrix Module NumberField

/-- Move the short vector to the first axis and recode the full carrier
in a pseudo-basis with that axis as its first ideal line. -/
noncomputable def planeSplit {n : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (one : Fin n → ℚ) (x : WrittenLattice n 2) (v : Fin 2 → Fin n → ℚ) :
    WrittenCovariance (n := n) (r := 2) × WrittenLattice n 2 :=
  let B := planeFirstFrame one v
  let rows (j : Fin (2*n)) := Function.curry (periodSolve T B (Function.uncurry (periodParentRows x j)))
  let H := periodFieldMatMul T Bᵀ (periodFieldMatMul T x.2 B)
  let R := tableModificationRecode T one H (Submodule.span ℤ (Set.range rows))
  (periodFieldMatMul T B R.1,R.2)

set_option maxHeartbeats 2100000 in
theorem planeSplit_spec {n : ℕ} {F : Type} [Field F] [NumberField F]
    {θ : Basis (Fin n) ℚ F} {T : Fin n → Fin n → Fin n → ℚ}
    (hT : IsMultiplicationTable θ T) (B₀ : Basis (Fin n) ℤ (𝓞 F)) (hB₀ : ∀ i, (B₀ i : F) = θ i)
    (one : Fin n → ℚ) (oneEq : θ.equivFun.symm one = 1)
    (x : WrittenLattice n 2) (M : HermitianLattice F (Fin 2)) (hx : IsEncodingOf θ x M)
    [M.Full] (v : Fin 2 → Fin n → ℚ) (nz : (fun i => θ.equivFun.symm (v i)) ≠ 0) :
    let R := planeSplit T one x v
    let C := R.1.map θ.equivFun.symm
    ∃ (injective : Function.Injective C.mulVec) (U' : LatData F (Fin 2)),
      U'.lat = M.pull C injective ∧ IsEncodingOf θ R.2 U'.lat ∧
      C.col 0 = fun i => θ.equivFun.symm (v i) := by
  intro R C
  let B := planeFirstFrame one v
  let D := B.map θ.equivFun.symm
  obtain ⟨inj,col⟩ := planeFirstFrame_spec θ one oneEq v nz
  have unit : IsUnit D.det := (isUnit_iff_isUnit_det _).mp (Matrix.mulVec_injective_iff_isUnit.mp inj)
  let rows (j : Fin (2*n)) := Function.curry (periodSolve T B (Function.uncurry (periodParentRows x j)))
  let H := periodFieldMatMul T Bᵀ (periodFieldMatMul T x.2 B)
  let L := M.pull D inj
  have hH : L.metric.Over (H.map θ.equivFun.symm) := by
    have eq : H.map θ.equivFun.symm = Dᵀ*(x.2.map θ.equivFun.symm)*D := by
      unfold H
      rw [periodFieldMatMul_decode_of_table hT,periodFieldMatMul_decode_of_table hT,
        Matrix.transpose_map,Matrix.mul_assoc]
    rw [eq]
    exact hx.2.2.pullBack D inj
  let read := periodReadTableau θ (Equiv.refl (Fin 2))
  let X := Submodule.span ℤ (Set.range rows)
  have prod (j : Fin (2*n)) : read (rows j) = D⁻¹ *ᵥ read (periodParentRows x j) :=
    primePowerSolve_eq hT B _ unit
  have carrier : X.map read = L.carrierModule.restrictScalars ℤ := by
    let inv : (Fin 2 → F) →ₗ[ℤ] (Fin 2 → F) := (D⁻¹).mulVecLin.restrictScalars ℤ
    have eq : read ∘ rows = inv ∘ (read ∘ periodParentRows x) := funext prod
    dsimp only [X]
    rw [Submodule.map_span,← Set.range_comp,eq,Set.range_comp,← Submodule.map_span]
    have sp : Submodule.span ℤ (Set.range (read ∘ periodParentRows x)) =
        M.carrierModule.restrictScalars ℤ := writtenParentRows_span x hx
    rw [sp]
    ext z
    change z ∈ (M.carrierModule.restrictScalars ℤ).map inv ↔ D *ᵥ z ∈ M.carrierModule
    constructor
    · rintro ⟨w,hw,rfl⟩
      change D *ᵥ (D⁻¹ *ᵥ w) ∈ M.carrierModule
      rwa [mulVec_mulVec,mul_nonsing_inv _ unit,one_mulVec]
    · intro hz
      refine ⟨D *ᵥ z,hz,?_⟩
      change D⁻¹ *ᵥ (D *ᵥ z) = z
      rw [mulVec_mulVec,nonsing_inv_mul _ unit,one_mulVec]
  have lf : L.Full := by
    dsimp only [L]
    infer_instance
  obtain ⟨iR,U',lat,enco,tri,diag⟩ := tableFullRecode_spec hT B₀ hB₀ one oneEq L lf H hH X carrier
  let P := (tableModificationRecode T one H X).1.map θ.equivFun.symm
  have mul : C = D*P := periodFieldMatMul_decode_of_table hT _ _
  have ci : Function.Injective C.mulVec := by
    rw [mul]
    intro a b h
    rw [← mulVec_mulVec,← mulVec_mulVec] at h
    exact iR (inj h)
  refine ⟨ci,U',?_,enco,?_⟩
  · rw [lat]
    apply HermitianLattice.ext
    · ext z
      change D *ᵥ (P *ᵥ z) ∈ M.carrierModule ↔ C *ᵥ z ∈ M.carrierModule
      rw [mul,mulVec_mulVec]
    · apply Metric.ext
      funext w
      simp only [L,HermitianLattice.pull,Metric.gram_pullBack_real]
      rw [mul,Matrix.map_mul,transpose_mul]
      simp only [Matrix.mul_assoc]
      rfl
  · rw [mul,← col]
    change (D*P).col 0 = D.col 0
    have zero : P 1 0 = 0 := tri 0 1 (by decide)
    have one' : P 0 0 = 1 := diag 0
    ext i
    change (D*P) i 0 = D i 0
    simp [mul_apply,Fin.sum_univ_two,zero,one']

end SubexponentialFiltration
