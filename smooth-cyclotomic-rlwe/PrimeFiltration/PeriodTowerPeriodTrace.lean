import PrimeFiltration.PeriodTowerFields

namespace PrimeFiltration.OneField

open IsCyclotomicExtension Module NumberField

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K}

theorem periodExponentEquiv_eval (hz : IsPrimitiveRoot ζ p) (σ : K ≃ₐ[ℚ] K) :
    ζ ^ ((periodExponentEquiv p K σ : (ZMod p)ˣ) : ZMod p).val = σ ζ := by
  let z := IsCyclotomicExtension.zeta p ℚ K
  have hZ := IsCyclotomicExtension.zeta_spec p ℚ K
  have act := hZ.autToPow_spec ℚ σ
  change z ^ ((periodExponentEquiv p K σ : (ZMod p)ˣ) : ZMod p).val = σ z at act
  obtain ⟨t,_,e⟩ := hZ.eq_pow_of_pow_eq_one hz.pow_eq_one
  rw [← e, map_pow, ← act, ← pow_mul, ← pow_mul, Nat.mul_comm]

/-- The coset period in the fixed field is precisely the relative trace
of the power indexed by its representative. -/
theorem periodTowerPeriod_trace (hz : IsPrimitiveRoot ζ p) (d : ℕ)
    (r : (ZMod p)ˣ) (C : Finset (ZMod p))
    (coset : ∀ a, a ∈ C ↔ ∃ u : periodPowerSubgroup p d, a = ↑(r*u.1)) :
    let F := periodTowerField p K d
    ((Algebra.trace F K (ζ ^ (r : ZMod p).val) : F) : K) = period ζ C := by
  classical
  intro F
  let : IsGalois ℚ K := IsCyclotomicExtension.isGalois {p} ℚ K
  let H := periodPowerSubgroup p d
  let e := periodExponentEquiv p K
  have fixing : F.fixingSubgroup = H.comap e.toMonoidHom :=
    IntermediateField.fixingSubgroup_fixedField _
  let toH : F.fixingSubgroup ≃ H := {
    toFun := fun u => ⟨e u.1, show u.1 ∈ H.comap e.toMonoidHom from fixing ▸ u.2⟩
    invFun := fun u => ⟨e.symm u.1, by
      rw [fixing]
      change e (e.symm u.1) ∈ H
      rw [e.apply_symm_apply]
      exact u.2⟩
    left_inv := fun u => Subtype.ext (e.symm_apply_apply u.1)
    right_inv := fun u => Subtype.ext (e.apply_symm_apply u.1) }
  let φ := F.fixingSubgroupEquiv.symm.toEquiv.trans toH
  let : Fintype H := Fintype.ofFinite H
  have eqC : C = Finset.univ.image fun u : H => ((r * u.1 : (ZMod p)ˣ) : ZMod p) := by
    ext a
    simpa only [Finset.mem_image, Finset.mem_univ, true_and, eq_comm (a := a)] using coset a
  rw [← IntermediateField.algebraMap_apply, trace_eq_sum_automorphisms, eqC, period, Finset.sum_image]
  · apply Fintype.sum_equiv φ
    intro σ
    have act : ζ ^ ((e (σ.restrictScalars ℚ) : (ZMod p)ˣ) : ZMod p).val = σ ζ :=
      periodExponentEquiv_eval hz (σ.restrictScalars ℚ)
    change σ (ζ ^ (r : ZMod p).val) =
      ζ ^ ((r * e (σ.restrictScalars ℚ) : (ZMod p)ˣ) : ZMod p).val
    rw [map_pow, ← act, ← pow_mul, pow_eq_pow_mod _ hz.pow_eq_one, Units.val_mul,
      ZMod.val_mul, Nat.mul_comm]
  · intro x _ y _ eq
    exact Subtype.ext (mul_left_cancel (Units.ext eq))

/-- A totally real tower field contains the conjugation automorphism
in its fixing subgroup. In exponent notation this is minus one. -/
theorem periodPowerSubgroup_neg_of_real (hz : IsPrimitiveRoot ζ p)
    (d : ℕ) [IsTotallyReal (periodTowerField p K d)] :
    (-1 : (ZMod p)ˣ) ∈ periodPowerSubgroup p d := by
  let F := periodTowerField p K d
  let e := periodExponentEquiv p K
  let σ := e.symm (-1)
  let w : K →ₐ[ℚ] ℂ := IsAlgClosed.lift
  have deg : ((e σ : (ZMod p)ˣ) : ZMod p).val = p-1 := by
    rw [e.apply_symm_apply]
    change (-(1 : ZMod p)).val = _
    rw [ZMod.val_neg_of_ne_zero, ZMod.val_one'']
    exact (Fact.out : p.Prime).ne_one
  have auto : σ ζ = ζ^(p-1) :=
    (deg ▸ periodExponentEquiv_eval hz σ).symm
  have root : (w ζ)^p = 1 := by rw [← map_pow, hz.pow_eq_one, map_one]
  have nz : w ζ ≠ 0 := (map_ne_zero w).2 (hz.ne_zero (Fact.out : p.Prime).ne_zero)
  have norm := Complex.norm_eq_one_of_pow_eq_one root (Fact.out : p.Prime).ne_zero
  have conjZeta : star (w ζ) = (w ζ)^(p-1) := by
    apply mul_left_cancel₀ nz
    rw [show w ζ * star (w ζ) = 1 from by simpa [norm] using Complex.mul_conj' (w ζ),
      ← pow_succ', Nat.sub_add_cancel (Fact.out : p.Prime).one_lt.le, root]
  have conjugation : w.comp σ.toAlgHom = ((starRingEnd ℂ).comp w.toRingHom).toRatAlgHom := by
    apply (hz.powerBasis ℚ).algHom_ext
    simp only [IsPrimitiveRoot.powerBasis_gen, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
      RingHom.toRatAlgHom_apply, RingHom.comp_apply, starRingEnd_apply, auto, map_pow]
    exact conjZeta.symm
  have fixes : σ ∈ F.fixingSubgroup := by
    intro x
    apply w.injective
    have lhs := congrFun (congrArg DFunLike.coe conjugation) (x : K)
    change w (σ x) = star (w (x : K)) at lhs
    let wF : F →+* ℂ := w.toRingHom.comp F.subtype
    have real := NumberField.IsTotallyReal.complexEmbedding_isReal wF
    have eval := RingHom.congr_fun (ComplexEmbedding.isReal_iff.1 real) x
    exact lhs.trans eval
  rw [show F.fixingSubgroup = (periodPowerSubgroup p d).comap e.toMonoidHom from
    IntermediateField.fixingSubgroup_fixedField _] at fixes
  change e σ ∈ periodPowerSubgroup p d at fixes
  exact e.apply_symm_apply (-1) ▸ fixes

end PrimeFiltration.OneField
