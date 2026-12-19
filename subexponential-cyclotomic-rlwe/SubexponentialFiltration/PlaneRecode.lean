import PrimeFiltration.TableModificationRecode
import PrimeFiltration.PrimePowerFrameInverse

namespace SubexponentialFiltration

open QL QL.P01 Matrix Module NumberField PrimeFiltration PrimeFiltration.OneField
open scoped Pointwise

private theorem fullPrefixIdeal_ne_zero {F : Type} [Field F] [NumberField F] {δ : ℕ}
    (M : HermitianLattice F (Fin δ)) (full : M.Full) (i : Fin δ) :
    periodPrefixIdeal M.carrierModule i ≠ 0 := by
  let Y := M.carrierModule
  let _ : M.Full := full
  have hspan : Submodule.span F (Y : Set (Fin δ → F)) = ⊤ := HermitianLattice.Full.span_eq (M := M)
  have hmem : Pi.single i (1 : F) ∈ Submodule.span F (Y : Set (Fin δ → F)) := by rw [hspan]; trivial
  obtain ⟨d, pos, mem⟩ := exists_nsmul_mem hmem
  have inPrefix : (d : F) • Pi.single i (1 : F) ∈ periodPrefix Y (i.val+1) := by
    refine periodPrefix_mem.2 ⟨mem, fun j hj => ?_⟩
    have ne : j ≠ i := fun eq => by subst j; omega
    simp [Pi.smul_apply, Pi.single_eq_of_ne ne]
  have value : (d : F) ∈ (periodPrefixIdeal Y i : Submodule (𝓞 F) F) := by
    rw [periodPrefixIdeal_eq (M.fg_of_le le_rfl)]
    exact ⟨_, inPrefix, by simp⟩
  intro eq
  rw [eq, FractionalIdeal.coe_zero, Submodule.mem_bot] at value
  exact (Nat.cast_ne_zero.mpr pos) value

/-- Full carriers give the injectivity required by the written prefix recode. -/
theorem tableFullRecode_pairing {n δ : ℕ} {F : Type} [Field F] [NumberField F]
    {θ : Basis (Fin n) ℚ F} {T : Fin n → Fin n → Fin n → ℚ}
    (hT : IsMultiplicationTable θ T) (M : HermitianLattice F (Fin δ)) (full : M.Full)
    (X : Submodule ℤ (Fin δ → Fin n → ℚ))
    (decodeX : X.map (periodReadTableau θ (Equiv.refl (Fin δ))) = M.carrierModule.restrictScalars ℤ)
    (i : Fin δ) :
    Function.Injective (periodIdealPairing T (periodPrefixIdealRows X i)) := by
  have fgY : M.carrierModule.FG := M.fg_of_le le_rfl
  have fgX : X.FG := (Submodule.fg_map_iff _ (periodReadTableau_injective θ (Equiv.refl (Fin δ)))).mp
    (decodeX.symm ▸ fgY.restrictScalars)
  exact periodIdealPairing_injective_of_table hT _ (fullPrefixIdeal_ne_zero M full i)
    (periodPrefixIdealRows_span θ decodeX fgX fgY i)

set_option maxHeartbeats 1800000 in
/-- The written prefix pseudo-basis algorithm is valid on any encoded full
carrier, including one moved so that the first axis is a selected line. -/
theorem tableFullRecode_spec {n δ : ℕ} {F : Type} [Field F] [NumberField F]
    {θ : Basis (Fin n) ℚ F} {T : Fin n → Fin n → Fin n → ℚ}
    (hT : IsMultiplicationTable θ T) (B₀ : Basis (Fin n) ℤ (𝓞 F)) (hB₀ : ∀ i, (B₀ i : F) = θ i)
    (one : Fin n → ℚ) (unit_eq : θ.equivFun.symm one = 1)
    (M : HermitianLattice F (Fin δ)) (full : M.Full)
    (G : Matrix (Fin δ) (Fin δ) (Fin n → ℚ)) (hG : M.metric.Over (G.map θ.equivFun.symm))
    (X : Submodule ℤ (Fin δ → Fin n → ℚ))
    (decodeX : X.map (periodReadTableau θ (Equiv.refl (Fin δ))) = M.carrierModule.restrictScalars ℤ) :
    let R := tableModificationRecode T one G X
    let B := R.1.map θ.equivFun.symm
    ∃ (hB : Function.Injective B.mulVec) (U' : LatData F (Fin δ)),
      U'.lat = M.pull B hB ∧ IsEncodingOf θ R.2 U'.lat ∧
      (∀ i j, i < j → B j i = 0) ∧ ∀ i, B i i = 1 := by
  intro R B
  let read := periodReadTableau θ (Equiv.refl (Fin δ))
  let Y := M.carrierModule
  have fgY : Y.FG := M.fg_of_le le_rfl
  have fgX : X.FG := (Submodule.fg_map_iff read (periodReadTableau_injective θ (Equiv.refl _))).1
    (decodeX.symm ▸ fgY.restrictScalars)
  let I := periodPrefixIdeal Y
  have nz (i : Fin δ) : I i ≠ 0 := fullPrefixIdeal_ne_zero M full i
  have fg (i : Fin δ) : (periodPrefixMultiple T X i).FG :=
    Submodule.fg_span (Set.finite_range _)
  let v (i : Fin δ) := read (tablePrefixVector T one X i)
  have pb : IsPseudoBasis Y I v := tablePrefixVector_isPseudoBasis hT B₀ hB₀ one unit_eq decodeX fgX fgY nz
  have frame : B = (Matrix.of v)ᵀ := rfl
  have unit := (Matrix.linearIndependent_rows_iff_isUnit (A := Matrix.of v)).1 pb.indep
  have hB : Function.Injective B.mulVec := by
    rw [frame]
    exact Matrix.mulVec_injective_iff_isUnit.2 ((Matrix.isUnit_transpose _).2 unit)
  have pull : R.2.2.map θ.equivFun.symm = Bᵀ * (G.map θ.equivFun.symm) * B := by
    change (periodFieldMatMul T R.1ᵀ (periodFieldMatMul T G R.1)).map θ.equivFun.symm = _
    rw [periodFieldMatMul_decode_of_table hT, periodFieldMatMul_decode_of_table hT,
      Matrix.transpose_map, Matrix.mul_assoc]
  let H := M.metric.pullBack B hB
  have gram : H.Over (R.2.2.map θ.equivFun.symm) := by
    rw [pull]
    exact hG.pullBack B hB
  let U' : LatData F (Fin δ) := ⟨I,nz,R.2.2.map θ.equivFun.symm,gram.totPos⟩
  have canonical (i : Fin δ) :=
    writtenCanonicalIdeal_spec_of_basis B₀ hB₀ (Matrix.of (periodPrefixIdealRows X i)) (nz i)
      (periodPrefixIdealRows_span θ decodeX fgX fgY i)
  refine ⟨hB,U',?_,⟨?_,?_,U'.over⟩,?_,?_⟩
  · refine HermitianLattice.ext ?_ (Metric.ext (funext fun w => (gram w).symm))
    change directSumOfIdeals I = preimageUnder B Y
    rw [frame, pb.preimageUnder_eq]
  · exact fun i => (canonical i).1
  · intro y
    change y ∈ directSumOfIdeals I ↔ _
    rw [mem_directSumOfIdeals]
    exact forall_congr' fun i => (SetLike.ext_iff.1 (canonical i).2 (y i)).symm

  · intro i j lt
    have incl := periodPrefixMultiple_map_of_table hT B₀ hB₀ decodeX fgX fgY i (nz i)
    have mem : v i ∈ (periodPrefixMultiple T X i).map read :=
      Submodule.mem_map_of_mem (zSolve_mem (fg i) (LinearMap.proj i) one)
    rw [incl] at mem
    change v i ∈ (↑((periodPrefixIdeal Y i)⁻¹) : Submodule (𝓞 F) F) • periodPrefix Y (i.val+1) at mem
    change v i j = 0
    refine Submodule.smul_induction_on (p := fun z : Fin δ → F => z j = 0) mem
      (fun a _ y hy => ?_) (fun _ _ ha hb => by simp [Pi.add_apply,ha,hb])
    simp [Pi.smul_apply,(periodPrefix_mem.1 hy).2 j lt]
  · intro i
    have identification := periodPrefixMultiple_map_of_table hT B₀ hB₀ decodeX fgX fgY i (nz i)
    let proj : (Fin δ → Fin n → ℚ) →ₗ[ℤ] (Fin n → ℚ) := LinearMap.proj i
    obtain ⟨u, hu, eq⟩ := Submodule.mem_map.1 (periodPrefixInverse_one fgY (nz i))
    obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.1 (identification.ge hu)
    have pivot : proj w = one := by
      apply θ.equivFun.symm.injective
      change θ.equivFun.symm (w i) = _
      rw [unit_eq]
      exact eq
    have solved := map_zSolve (fg i) (show one ∈
      (periodPrefixMultiple T X i).map proj from ⟨w,hw,pivot⟩)
    change θ.equivFun.symm (proj (zSolve (periodPrefixMultiple T X i) proj one)) = 1
    rw [solved,unit_eq]

/-- Put a nonzero vector in the first column of a written basis of the
plane, completing it with one of the two original coordinate vectors. -/
noncomputable def planeFirstFrame {n : ℕ} (one : Fin n → ℚ) (v : Fin 2 → Fin n → ℚ) :
    Matrix (Fin 2) (Fin 2) (Fin n → ℚ) :=
  Matrix.of fun i j => if j = 0 then v i else (Pi.single (if v 0 = 0 then 0 else 1) one : Fin 2 → Fin n → ℚ) i

theorem planeFirstFrame_spec {n : ℕ} {F : Type} [Field F] [NumberField F]
    (θ : Basis (Fin n) ℚ F) (one : Fin n → ℚ) (unit_eq : θ.equivFun.symm one = 1)
    (v : Fin 2 → Fin n → ℚ) (nz : (fun i => θ.equivFun.symm (v i)) ≠ 0) :
    let B := (planeFirstFrame one v).map θ.equivFun.symm
    Function.Injective B.mulVec ∧ B.col 0 = fun i => θ.equivFun.symm (v i) := by
  classical
  intro B
  have col : B.col 0 = fun i => θ.equivFun.symm (v i) := by
    funext i
    simp [B,planeFirstFrame]
  refine ⟨mulVec_injective_of_det_ne_zero ?_,col⟩
  change B.det ≠ 0
  rw [Matrix.det_fin_two]
  by_cases hz : v 0 = 0
  · have nz₁ : θ.equivFun.symm (v 1) ≠ 0 := by
      intro eq
      apply nz
      funext i
      fin_cases i <;> simp [hz,eq]
    simpa [B,planeFirstFrame,hz,unit_eq] using nz₁
  · have nz₀ : θ.equivFun.symm (v 0) ≠ 0 := fun eq => hz (θ.equivFun.symm.injective (eq.trans (map_zero _).symm))
    simpa [B,planeFirstFrame,hz,unit_eq] using nz₀

end SubexponentialFiltration
