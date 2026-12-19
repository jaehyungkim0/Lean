import PrimeFiltration.TableFullGroupRecode
import PrimeFiltration.SmoothTotientTowerForm

namespace PrimeFiltration

open QL QL.P01 Module NumberField Matrix OneField

/-- Change ambient coordinates into the supplied integral basis, then recode
the written carrier and Gram matrix in a pseudo-basis. -/
noncomputable def smoothRealInput {N n r k : ℕ} (C : Matrix (Fin N) (Fin n) ℚ)
    (T : Fin n → Fin n → Fin n → ℚ) (X : Fin k → Fin r → Fin N → ℚ)
    (G : Matrix (Fin r) (Fin r) (Fin N → ℚ)) :=
  let P := pinv C
  tableModificationRecode T (tableUnit T) (G.map (P *ᵥ ·))
    (Submodule.span ℤ (Set.range fun j a => P *ᵥ X j a))

theorem smoothRealInput_poly {Γ : Ctx} {N n r k : Γ.ι → ℕ}
    {C : ∀ i, Matrix (Fin (N i)) (Fin (n i)) ℚ} {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {X : ∀ i, Fin (k i) → Fin (r i) → Fin (N i) → ℚ}
    {G : ∀ i, Matrix (Fin (r i)) (Fin (r i)) (Fin (N i) → ℚ)}
    (hN : PolyU Γ N) (hn : PolyU Γ n) (hr : PolyU Γ r) (hk : PolyU Γ k)
    (hC : Poly Γ C) (hT : Poly Γ T) (hX : Poly Γ X) (hG : Poly Γ G)
    (injective : ∀ i j, Function.Injective (periodIdealPairing (T i) (periodPrefixIdealRows
      (Submodule.span ℤ (Set.range fun l a => pinv (C i) *ᵥ X i l a)) j))) :
    Poly Γ fun i => smoothRealInput (C i) (T i) (X i) (G i) := by
  let en := PolyEnum.fin hn
  let er := PolyEnum.fin hr
  let p := Poly.pinv (QL.Poly.const (1 : ℚ)) en hC (hκ := PolyEnum.fin hN)
  have gram : Poly Γ fun i => (G i).map (pinv (C i) *ᵥ ·) := by
    apply Poly.lam er
    apply Poly.lam er.weaken
    exact Poly.mulVec (QL.Poly.const (1 : ℚ)) p.weaken.weaken
      ((hG.weaken.weaken.app Poly.var.weaken).app Poly.var)
  have carrier : Poly Γ fun i l a => pinv (C i) *ᵥ X i l a := by
    apply Poly.lam (PolyEnum.fin hk)
    apply Poly.lam er.weaken
    exact Poly.mulVec (QL.Poly.const (1 : ℚ)) p.weaken.weaken
      ((hX.weaken.weaken.app Poly.var.weaken).app Poly.var)
  have zero := Poly.pi_zero er (Poly.pi_zero en (QL.Poly.const (0 : ℚ)))
  exact tableModificationRecode_poly hn hr hT (tableUnit_poly hn hT) gram
    (Poly.zspan_range zero carrier) (fun _ => Submodule.fg_span (Set.finite_range _)) injective

set_option maxHeartbeats 2000000 in
theorem smoothRealInput_spec {N n r k : ℕ} {K : Type} [Field K] [NumberField K]
    (ambient : Basis (Fin N) ℚ K) {F : Type} [Field F] [NumberField F] (embed : F →ₐ[ℚ] K)
    (b : Basis (Fin n) ℤ (𝓞 F)) (C : Matrix (Fin N) (Fin n) ℚ)
    (cols : ∀ j, C.col j = ambient.equivFun (embed (b j : F)))
    (T : Fin n → Fin n → Fin n → ℚ)
    (hT : IsMultiplicationTable (b.localizationLocalization ℚ (nonZeroDivisors ℤ) F) T)
    (U : HermitianLattice F (Fin r)) [U.Full]
    (a : Basis (Fin k) ℤ (U.carrierModule.restrictScalars ℤ))
    (G : Matrix (Fin r) (Fin r) F) (metricOver : U.metric.Over G) :
    let θ := b.localizationLocalization ℚ (nonZeroDivisors ℤ) F
    let X := fun j t => ambient.equivFun (embed ((a j).val t))
    let W := G.map (fun v : F => ambient.equivFun (embed v))
    let R := smoothRealInput C T X W
    let B := R.1.map θ.equivFun.symm
    (∃ (hB : Function.Injective B.mulVec) (V : LatData F (Fin r)),
      V.lat = U.pull B hB ∧ IsEncodingOf θ R.2 V.lat) ∧
    (∀ j, Function.Injective (periodIdealPairing T (periodPrefixIdealRows
      (Submodule.span ℤ (Set.range fun l t => pinv C *ᵥ X l t)) j))) ∧
    ∀ l, periodReadTableau θ (Equiv.refl (Fin r)) (fun t => pinv C *ᵥ X l t) = (a l).val := by
  intro θ X W R B
  have equal (j) : (b j : F) = θ j := (Basis.localizationLocalization_apply ..).symm
  have C_eq : C = LinearMap.toMatrix θ ambient embed.toLinearMap := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    exact congrFun (equal j ▸ cols j) i
  have mul (z : Fin n → ℚ) : C *ᵥ z = ambient.equivFun (embed (θ.equivFun.symm z)) := by
    have eq := embed.toLinearMap.toMatrix_mulVec_repr θ ambient (θ.equivFun.symm z)
    change (LinearMap.toMatrix θ ambient embed.toLinearMap) *ᵥ θ.equivFun (θ.equivFun.symm z) = _ at eq
    rw [C_eq]
    simpa only [LinearEquiv.apply_symm_apply, Basis.equivFun_apply, AlgHom.toLinearMap_apply] using eq
  have inj : Function.Injective C.mulVec := by
    intro u v h
    apply θ.equivFun.symm.injective
    exact embed.injective (ambient.equivFun.injective ((mul u).symm.trans (h.trans (mul v))))
  have read (z : F) : θ.equivFun.symm (pinv C *ᵥ ambient.equivFun (embed z)) = z := by
    rw [← LinearEquiv.symm_apply_apply θ.equivFun z, ← mul, mulVec_mulVec, pinv_mul_eq_one inj, one_mulVec]
  let Y := Submodule.span ℤ (Set.range fun l t => pinv C *ᵥ X l t)
  have coordinate (j : Fin k) : periodReadTableau θ (Equiv.refl (Fin r)) (fun t => pinv C *ᵥ X j t) =
      (a j).val := funext fun t => read ((a j).val t)
  have decode : Y.map (periodReadTableau θ (Equiv.refl (Fin r))) = U.carrierModule.restrictScalars ℤ := by
    rw [Submodule.map_span, ← Set.range_comp, Function.comp_def, funext coordinate]
    have span := congrArg (Submodule.map (U.carrierModule.restrictScalars ℤ).subtype) a.span_eq
    simpa only [Submodule.map_span, ← Set.range_comp, Function.comp_def, Submodule.map_top,
      Submodule.range_subtype, Submodule.subtype_apply] using span
  have metric : (W.map (pinv C *ᵥ ·)).map θ.equivFun.symm = G := by
    apply Matrix.ext
    intro i j
    exact read (G i j)
  have one : θ.equivFun.symm (tableUnit T) = 1 := by rw [tableUnit_correct hT, LinearEquiv.symm_apply_apply]
  refine ⟨tableFullGroupRecode_spec hT b equal _ one U _ (by rwa [metric]) Y decode, ?_, coordinate⟩
  intro j
  have fgY : Y.FG := Submodule.fg_span (Set.finite_range _)
  exact periodIdealPairing_injective_of_table hT _
    (periodPrefixIdeal_ne_zero_of_span U.carrierModule U.finitelyGenerated HermitianLattice.Full.span_eq j)
    (periodPrefixIdealRows_span θ decode fgY U.finitelyGenerated j)

end PrimeFiltration
