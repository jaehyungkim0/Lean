import PrimeFiltration.SmoothTotientBoxBasis
import PrimeFiltration.SmoothTotientTracePeriods

namespace PrimeFiltration

open QL Matrix Module NumberField

/-- Select independent trace periods, convert the original integer basis into
their coordinates, and perform Hermite reduction in those coordinates. -/
noncomputable def shortColumnRows {n d : ℕ} (P : Fin n → Fin d → ℚ) :=
  let A := (of (P ∘ indepIdx ℚ P))ᵀ
  fun j => A *ᵥ boxRows (pinv A) j

theorem shortColumnRows_poly {Γ : Ctx} {n d : Γ.ι → ℕ} {P : ∀ i, Fin (n i) → Fin (d i) → ℚ}
    (hn : PolyU Γ n) (hd : PolyU Γ d) (hp : Poly Γ P) : Poly Γ fun i => shortColumnRows (P i) := by
  let one := QL.Poly.const (Γ := Γ) (1 : ℚ)
  have ids := Poly.indepIdx one hp (hκ := PolyEnum.fin hn)
  let ed := PolyEnum.fin hd
  have sel : Poly Γ fun i => P i ∘ indepIdx ℚ (P i) := Poly.lam ids.enum_of_fun (hp.weaken.app (ids.weaken.app Poly.var))
  have A := Poly.transpose ed sel
  have dim := Poly.un_finrank_span one hp (hκ := PolyEnum.fin hn)
  have rows := boxRows_poly dim hd (Poly.pinv one ids.enum_of_fun A (hκ := ed))
  exact Poly.lam ids.enum_of_fun (Poly.mulVec one.weaken A.weaken (rows.weaken.app Poly.var))

/-- For a full spanning family of integral elements bounded at every place by
H, the output basis has every conjugate bounded by dH. -/
theorem shortColumnRows_spec {n d : ℕ} {F : Type} [Field F] [NumberField F]
    (c : Basis (Fin d) ℚ F) (B : Basis (Fin d) ℤ (𝓞 F)) (same : ∀ j, (B j : F) = c j)
    (P : Fin n → Fin d → ℚ) (span : Submodule.span ℚ (Set.range P) = ⊤)
    (int : ∀ j, IsIntegral ℤ (c.equivFun.symm (P j)))
    {H : ℝ} (short : ∀ j (w : InfinitePlace F), w (c.equivFun.symm (P j)) ≤ H) :
    ∃ C : Basis (Fin (finrank ℚ (Submodule.span ℚ (Set.range P)))) ℤ (𝓞 F),
      (∀ j, c.equivFun (C j : F) = shortColumnRows P j) ∧
      ∀ j (w : InfinitePlace F), w (C j : F) ≤ d*H := by
  let s := finrank ℚ (Submodule.span ℚ (Set.range P))
  let ids := indepIdx ℚ P
  let v := P ∘ ids
  have full : ⊤ ≤ Submodule.span ℚ (Set.range v) := (span_indepIdx P).trans span |>.ge
  let b := (Basis.mk (linearIndependent_indepIdx P) full).map c.equivFun.symm
  have basis (i : Fin s) : b i = c.equivFun.symm (v i) := by
    rw [Basis.map_apply, show (Basis.mk (linearIndependent_indepIdx P) full) i = v i from
      congrFun (Basis.coe_mk ..) i]
  let A := (of v)ᵀ
  have mat : A = LinearMap.toMatrix b c LinearMap.id := by
    ext i j
    rw [LinearMap.toMatrix_apply, LinearMap.id_apply, basis]
    change v j i = c.equivFun (c.equivFun.symm (v j)) i
    rw [LinearEquiv.apply_symm_apply]
  have lift (z : Fin s → ℚ) : A *ᵥ z = c.equivFun (b.equivFun.symm z) := by
    have h := LinearMap.toMatrix_mulVec_repr b c (LinearMap.id : F →ₗ[ℚ] F) (b.equivFun.symm z)
    change (LinearMap.toMatrix b c LinearMap.id) *ᵥ b.equivFun (b.equivFun.symm z) = c.equivFun (b.equivFun.symm z) at h
    simpa only [mat, LinearEquiv.apply_symm_apply] using h
  have inj : Function.Injective A.mulVec := fun x y h =>
    b.equivFun.symm.injective (c.equivFun.injective ((lift x).symm.trans (h.trans (lift y))))
  have inv (j : Fin d) : (pinv A).col j = b.equivFun (B j : F) := by
    rw [same]
    have eq : A *ᵥ b.equivFun (c j) = Pi.single j 1 := by
      rw [lift, LinearEquiv.symm_apply_apply]
      ext i
      simp [Pi.single_apply, eq_comm]
    have res := congrArg (fun z => pinv A *ᵥ z) eq
    rw [mulVec_mulVec, pinv_mul_eq_one inj, one_mulVec, mulVec_single_one] at res
    exact res.symm
  obtain ⟨C, coords, box⟩ := boxRows_integerBasis b (fun j => basis j ▸ int (ids j)) B (pinv A) inv
  refine ⟨C, fun j => ?_, fun j w => ?_⟩
  · change _ = A *ᵥ boxRows (pinv A) j
    rw [← coords, lift, LinearEquiv.symm_apply_apply]
  · have size : s = d := (congrArg (fun X : Submodule ℚ (Fin d → ℚ) => finrank ℚ X) span).trans (by simp)
    calc
      _ = w (∑ k, b.repr (C j : F) k • b k) := congrArg w (b.sum_repr _).symm
      _ ≤ ∑ k, w (b.repr (C j : F) k • b k) := w.val.sum_le _ _
      _ ≤ ∑ _k : Fin s, H := by
        apply Finset.sum_le_sum
        intro k _
        rw [Algebra.smul_def, map_mul]
        change w ((b.repr (C j : F) k : ℚ) : F) * w (b k) ≤ H
        rw [InfinitePlace.map_ratCast]
        have coeff : ‖b.repr (C j : F) k‖ ≤ 1 := by
          rw [← Rat.norm_cast_real, Real.norm_eq_abs]
          have e : b.repr (C j : F) k = boxRows (pinv A) j k := congrFun (coords j) k
          rw [e]
          exact_mod_cast box j k
        exact (mul_le_of_le_one_left (w.val.nonneg _) coeff).trans (basis k ▸ short (ids k) w)
      _ = _ := by simp [size]

end PrimeFiltration
