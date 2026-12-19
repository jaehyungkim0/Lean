import PrimeFiltration.SmoothTotientFixedCoordinates
import QL.Data.ZModule.Subgroup

namespace PrimeFiltration

open QL Matrix Module NumberField

/-- Stack all fixed-field equations and restrict them to integral ambient coordinates. -/
noncomputable def fixedEquations (m n : ℕ) [NeZero m] (gs : List ℕ) :
    (Fin n → ℤ) →ₗ[ℤ] (Fin gs.length → Fin n → ℚ) :=
  let cast := LinearMap.pi fun j : Fin n => (Algebra.linearMap ℤ ℚ).comp (LinearMap.proj j)
  LinearMap.pi fun s => (((ambientAction m n (gs.get s)).mulVecLin - LinearMap.id).restrictScalars ℤ).comp cast

/-- Written generators of the integral solutions, with the empty generator list allowed. -/
noncomputable def fixedIntegerRows (m n : ℕ) [NeZero m] (gs : List ℕ) : List (Fin n → ℤ) :=
  List.ofFn (zgen (LinearMap.ker (fixedEquations m n gs)))

theorem fixedIntegerRows_poly {Γ : Ctx} {m n : Γ.ι → ℕ} [∀ i, NeZero (m i)]
    {gs : Γ.ι → List ℕ} (hm : PolyU Γ m) (hn : PolyU Γ n) (hgs : Poly Γ gs) :
    Poly Γ fun i => fixedIntegerRows (m i) (n i) (gs i) := by
  apply Poly.zgen_list
  let en := PolyEnum.fin hn
  let el := PolyEnum.fin hgs.un_length
  have zero : Poly Γ fun i => (0 : Fin (gs i).length → Fin (n i) → ℚ) :=
    Poly.lam el (Poly.lam en.weaken (QL.Poly.const (0 : ℚ)))
  apply Poly.zker_int (f := fun i => fixedEquations (m i) (n i) (gs i)) en zero
  apply Poly.lam el.weaken
  let Δ := Γ.all fun i => Fin (n i) → ℤ
  let Ω := Δ.all fun i => Fin (gs i.1).length
  have g : Poly Ω fun i => (gs i.1.1).get i.2.1 := hgs.weaken.weaken.list_get_apply Poly.var
  have x : Poly Ω fun i => fun j => (i.1.2.1 j : ℚ) :=
    (show Poly Ω (fun i => i.1.2.1) from Poly.var.weaken).fun_intCast
  have y := Poly.mulVec (QL.Poly.const (1 : ℚ)) (ambientAction_poly hm.weaken.weaken hn.weaken.weaken g) x
  exact Poly.lam en.weaken.weaken ((y.weaken.app Poly.var).rat_sub (x.weaken.app Poly.var))

theorem fixedIntegerRows_spec {m : ℕ} [NeZero m] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {m} ℚ K] {ζ : K} (root : IsPrimitiveRoot ζ m)
    (gens : List (ZMod m)ˣ) (z : Fin (root.powerBasis ℚ).dim → ℤ) :
    let b := root.powerBasis ℚ
    z ∈ Submodule.span ℤ {y | y ∈ fixedIntegerRows m b.dim (gens.map fun u => u.val.val)} ↔
      b.basis.equivFun.symm (fun i => (z i : ℚ)) ∈ cyclotomicFixedField K gens := by
  let b := root.powerBasis ℚ
  let gs := gens.map fun u : (ZMod m)ˣ => u.val.val
  let x := fun i => (z i : ℚ)
  have mem := mem_fixedField_iff_ambientAction root gens (b.basis.equivFun.symm x)
  dsimp only at mem ⊢
  rw [mem, LinearEquiv.apply_symm_apply, fixedIntegerRows,
    span_ofFn_zgen Submodule.FG.of_finite]
  change fixedEquations m b.dim gs z = 0 ↔ _
  constructor
  · intro h g hg
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hg
    let s : Fin gs.length := ⟨j, by simp [gs]⟩
    have eq := congrFun h s
    change ambientAction m b.dim (gs.get s) *ᵥ x - x = 0 at eq
    simpa [gs, s] using sub_eq_zero.mp eq
  · intro h
    funext s
    let j : Fin gens.length := ⟨s, by simpa [gs] using s.isLt⟩
    change ambientAction m b.dim (gs.get s) *ᵥ x - x = 0
    apply sub_eq_zero.mpr
    simpa [gs, j] using h (gens.get j) (List.get_mem ..)

/-- The rational power coordinates describe an algebraic integer exactly when all
entries are integers. The ambient integral and rational bases use the same root. -/
theorem integral_iff_integerPowerCoords {m : ℕ} [NeZero m] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {m} ℚ K] {ζ : K} (root : IsPrimitiveRoot ζ m) (x : K) :
    let b := root.powerBasis ℚ
    IsIntegral ℤ x ↔ ∃ z : Fin b.dim → ℤ, b.basis.equivFun x = fun i => (z i : ℚ) := by
  let b := root.powerBasis ℚ
  let ib := root.integralPowerBasis
  have dim : ib.dim = b.dim := root.integralPowerBasis_dim.trans
    ((IsCyclotomicExtension.Rat.finrank m K).symm.trans b.finrank)
  let B := ib.basis.reindex (finCongr dim)
  have same (i : Fin b.dim) : (B i : K) = b.basis i := by
    change ((ib.basis.reindex (finCongr dim) i : 𝓞 K) : K) = b.basis i
    rw [Basis.reindex_apply, ib.basis_eq_pow, b.basis_eq_pow, show ib.gen = root.toInteger from
      root.integralPowerBasis_gen, show b.gen = ζ from root.powerBasis_gen ℚ]
    rfl
  have decode (z : Fin b.dim → ℤ) :
      (B.equivFun.symm z : K) = b.basis.equivFun.symm (fun i => (z i : ℚ)) := by
    rw [B.equivFun_symm_apply, b.basis.equivFun_symm_apply]
    change algebraMap (𝓞 K) K (∑ _, _) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_zsmul]
    change z i • (B i : K) = (z i : ℚ) • b.basis i
    simp [same, Algebra.smul_def]
  constructor
  · intro hx
    let u : 𝓞 K := ⟨x, hx⟩
    refine ⟨B.equivFun u, ?_⟩
    apply b.basis.equivFun.symm.injective
    rw [LinearEquiv.symm_apply_apply, ← decode, LinearEquiv.symm_apply_apply]
    rfl
  · rintro ⟨z, hz⟩
    have hx := congrArg b.basis.equivFun.symm hz
    rw [LinearEquiv.symm_apply_apply, ← decode] at hx
    exact hx ▸ (B.equivFun.symm z).property

/-- The rows span the full ring of integers of the indicated subfield, represented
in the original rational power coordinates. -/
theorem fixedIntegerRows_ringOfIntegers {m : ℕ} [NeZero m] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {m} ℚ K] {ζ : K} (root : IsPrimitiveRoot ζ m)
    (gens : List (ZMod m)ˣ) (x : K) :
    let b := root.powerBasis ℚ
    (IsIntegral ℤ x ∧ x ∈ cyclotomicFixedField K gens) ↔
      ∃ z ∈ Submodule.span ℤ {y | y ∈ fixedIntegerRows m b.dim (gens.map fun u => u.val.val)},
        b.basis.equivFun x = fun i => (z i : ℚ) := by
  let b := root.powerBasis ℚ
  have hi := integral_iff_integerPowerCoords root x
  dsimp only at hi ⊢
  rw [hi]
  constructor
  · rintro ⟨⟨z, hz⟩, hx⟩
    refine ⟨z, (fixedIntegerRows_spec root gens z).mpr ?_, hz⟩
    rwa [← hz, LinearEquiv.symm_apply_apply]
  · rintro ⟨z, hz, eq⟩
    refine ⟨⟨z, eq⟩, ?_⟩
    have hx := (fixedIntegerRows_spec root gens z).mp hz
    rwa [← eq, LinearEquiv.symm_apply_apply] at hx

end PrimeFiltration
