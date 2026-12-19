import SubexponentialFiltration.PlaneSplit
import SubexponentialFiltration.BlockVectorSize

namespace SubexponentialFiltration

open QL QL.P01 PrimeFiltration OneField Matrix Module NumberField

theorem planeFirstFrame_poly {Γ : Ctx} {n : Γ.ι → ℕ}
    {one : ∀ i, Fin (n i) → ℚ} {v : ∀ i, Fin 2 → Fin (n i) → ℚ}
    (hn : PolyU Γ n) (ho : Poly Γ one) (hv : Poly Γ v) :
    Poly Γ fun i => planeFirstFrame (one i) (v i) := by
  classical
  let er : PolyEnum Γ (fun _ => Fin 2) := PolyEnum.fin (Poly.un_const 2)
  let zero : Poly Γ (fun i => (0 : Fin (n i) → ℚ)) :=
    Poly.fun_const (PolyEnum.fin hn) (QL.Poly.const (0 : ℚ))
  let d := Poly.ite' ((hv.app (QL.Poly.const (0 : Fin 2))).eq zero)
    (QL.Poly.const (0 : Fin 2)) (QL.Poly.const (1 : Fin 2))
  let other := Poly.pi_single er d ho zero
  unfold planeFirstFrame
  apply Poly.matrix_of
  apply Poly.lam er
  let Δ := Γ.all (fun _ => Fin 2)
  have i : Poly Δ (fun i => i.2.1) := Poly.var
  apply Poly.lam er.weaken
  let Ω := Δ.all (fun _ => Fin 2)
  have j : Poly Ω (fun i => i.2.1) := Poly.var
  exact Poly.ite' (j.eq (QL.Poly.const (0 : Fin 2)))
    ((hv.weaken.app i).weaken) ((other.weaken.app i).weaken)

set_option maxHeartbeats 2700000 in
theorem planeSplit_poly {Γ : Ctx} {n : Γ.ι → ℕ}
    {F : Γ.ι → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)]
    {θ : ∀ i, Basis (Fin (n i)) ℚ (F i)}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {one : ∀ i, Fin (n i) → ℚ} {v : ∀ i, Fin 2 → Fin (n i) → ℚ}
    {x : ∀ i, WrittenLattice (n i) 2} {M : ∀ i, HermitianLattice (F i) (Fin 2)}
    (table : ∀ i, IsMultiplicationTable (θ i) (T i)) (unit : ∀ i, (θ i).equivFun.symm (one i) = 1)
    (enc : ∀ i, IsEncodingOf (θ i) (x i) (M i)) (full : ∀ i, (M i).Full)
    (nz : ∀ i, (fun j => (θ i).equivFun.symm (v i j)) ≠ 0)
    (hn : PolyU Γ n) (hT : Poly Γ T) (ho : Poly Γ one) (hx : Poly Γ x) (hv : Poly Γ v) :
    Poly Γ fun i => planeSplit (T i) (one i) (x i) (v i) := by
  let two : PolyU Γ (fun _ => 2) := Poly.un_const 2
  let er := PolyEnum.fin two
  let en := PolyEnum.fin hn
  let eb := PolyEnum.fin (two.un_mul hn)
  let B (i : Γ.ι) := planeFirstFrame (one i) (v i)
  let rows (i : Γ.ι) (j : Fin (2*n i)) :=
    Function.curry (periodSolve (T i) (B i) (Function.uncurry (periodParentRows (x i) j)))
  let H (i : Γ.ι) := periodFieldMatMul (T i) (B i)ᵀ (periodFieldMatMul (T i) (x i).2 (B i))
  let X (i : Γ.ι) := Submodule.span ℤ (Set.range (rows i))
  let R (i : Γ.ι) := tableModificationRecode (T i) (one i) (H i) (X i)
  have hB := planeFirstFrame_poly hn ho hv
  have hH : Poly Γ H := periodFieldMatMul_poly hn two hT (Poly.transpose er hB er)
    (periodFieldMatMul_poly hn two hT hx.snd hB)
  let Δ := Γ.all fun i => Fin (2*n i)
  have y : Poly Δ (fun i => periodParentRows (x i.1) i.2.1) :=
    (periodParentRows_poly hn two hx).weaken.app Poly.var
  have y' : Poly Δ (fun i => Function.uncurry (periodParentRows (x i.1) i.2.1)) :=
    Poly.lam (er.prod en).weaken ((y.weaken.app Poly.var.fst).app Poly.var.snd)
  have solved := periodSolve_poly en.weaken er.weaken hT.weaken hB.weaken y'
  have r : Poly Δ (fun i => rows i.1 i.2.1) :=
    Poly.lam er.weaken (Poly.lam en.weaken.weaken (solved.weaken.weaken.app
      (Poly.var.weaken.mk Poly.var)))
  have zero : Poly Γ (fun i => (0 : Fin 2 → Fin (n i) → ℚ)) :=
    Poly.fun_const er (Poly.fun_const en (QL.Poly.const (0:ℚ)))
  have hX : Poly Γ X := Poly.zspan_range zero (Poly.lam eb r)
  have pair (i : Γ.ι) (j : Fin 2) :
      Function.Injective (periodIdealPairing (T i) (periodPrefixIdealRows (X i) j)) := by
    let _ : (M i).Full := full i
    let D := (B i).map (θ i).equivFun.symm
    obtain ⟨inj,_⟩ := planeFirstFrame_spec (θ i) (one i) (unit i) (v i) (nz i)
    have invert : IsUnit D.det := (isUnit_iff_isUnit_det _).mp (Matrix.mulVec_injective_iff_isUnit.mp inj)
    let L := (M i).pull D inj
    let read := periodReadTableau (θ i) (Equiv.refl (Fin 2))
    let inv : (Fin 2 → F i) →ₗ[ℤ] (Fin 2 → F i) := (D⁻¹).mulVecLin.restrictScalars ℤ
    have solve : read ∘ rows i = inv ∘ (read ∘ periodParentRows (x i)) :=
      funext (fun k => primePowerSolve_eq (table i) (B i) _ invert)
    have carrier : (X i).map read = L.carrierModule.restrictScalars ℤ := by
      dsimp only [X]
      have sp : Submodule.span ℤ (Set.range (read ∘ periodParentRows (x i))) =
          (M i).carrierModule.restrictScalars ℤ := writtenParentRows_span (x i) (enc i)
      rw [Submodule.map_span,← Set.range_comp,solve,Set.range_comp,← Submodule.map_span,sp]
      ext z
      change z ∈ ((M i).carrierModule.restrictScalars ℤ).map inv ↔ D *ᵥ z ∈ (M i).carrierModule
      constructor
      · rintro ⟨w,hw,rfl⟩
        change D *ᵥ (D⁻¹ *ᵥ w) ∈ (M i).carrierModule
        rwa [mulVec_mulVec,mul_nonsing_inv _ invert,one_mulVec]
      · intro hz
        refine ⟨D *ᵥ z,hz,?_⟩
        change D⁻¹ *ᵥ (D *ᵥ z) = z
        rw [mulVec_mulVec,nonsing_inv_mul _ invert,one_mulVec]
    exact tableFullRecode_pairing (table i) L (by dsimp only [L]; infer_instance) (X i) carrier j
  have hR : Poly Γ R :=
    tableModificationRecode_poly hn two hT ho hH hX (fun _ => Submodule.fg_span (Set.finite_range _)) pair
  exact (periodFieldMatMul_poly hn two hT hB hR.fst).mk hR.snd

end SubexponentialFiltration
