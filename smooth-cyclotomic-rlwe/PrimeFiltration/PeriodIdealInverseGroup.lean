import PrimeFiltration.PeriodIdealNorm
import PrimeFiltration.PeriodIntegerCoordinates
import QL.Data.ZModule.Subgroup

namespace PrimeFiltration.OneField

open QL QL.P01 Matrix Module NumberField

/-- A row of the pairing map is multiplication by one of the given ideal
generators in the actual written field table. -/
def periodIdealPairing {n : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (b : Fin n → Fin n → ℚ) : (Fin n → ℚ) →ₗ[ℤ] (Fin n → Fin n → ℚ) :=
  LinearMap.pi fun j => ((periodRegular T (b j)).mulVecLin).restrictScalars ℤ

/-- The inverse ideal consists of elements pairing integrally with all
generators. Compute an integer-lattice preimage of the pairing map. -/
noncomputable def writtenPeriodIdealInverse {n : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (b : Fin n → Fin n → ℚ) : Submodule ℤ (Fin n → ℚ) :=
  (LinearMap.range (periodIntegerEmbedding (n := n) (δ := n) 1)).comap (periodIdealPairing T b)

theorem writtenPeriodIdealInverse_poly {Γ : Ctx} {n : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {b : ∀ i, Fin (n i) → Fin (n i) → ℚ}
    (hn : PolyU Γ n) (hT : Poly Γ T) (hb : Poly Γ b)
    (injective : ∀ i, Function.Injective (periodIdealPairing (T i) (b i))) :
    Poly Γ fun i => writtenPeriodIdealInverse (T i) (b i) := by
  let en := PolyEnum.fin hn
  let eni := PolyEnum.fin (hn.un_mul hn)
  have z : Poly Γ fun i => (0 : Fin (n i) → ℚ) := Poly.fun_const en (Poly.const 0)
  have zz : Poly Γ fun i => (0 : Fin (n i) → Fin (n i) → ℚ) := Poly.fun_const en z
  let X i := LinearMap.range (periodIntegerEmbedding (n := n i) (δ := n i) 1)
  have hX : Poly Γ X := by
    refine Poly.zrange_int eni zz ?_
    apply Poly.lam en.weaken
    apply Poly.lam en.weaken.weaken
    let E := ((Γ.all fun i => Fin (n i*n i) → ℤ).all fun u => Fin (n u.1)).all
      fun u => Fin (n u.1.1)
    have h : Poly E fun u => finProdFinEquiv (u.1.2.1,u.2.1) := by
      let a (u : E.ι) := u.1.2.1
      let k (u : E.ι) := u.2.1
      have ha : Poly E a := Poly.var.weaken
      have hk : Poly E k := Poly.var
      exact Poly.fin_mk (h := fun u => (finProdFinEquiv (a u,k u)).isLt)
        (hk.fin_val.nat_add (hn.toPoly.weaken.weaken.weaken.nat_mul ha.fin_val))
    have coef : Poly E fun u => u.1.1.2.1 (finProdFinEquiv (u.1.2.1,u.2.1)) :=
      Poly.var.weaken.weaken.app h
    exact (coef.rat_intCast).congr fun u => by simp [periodIntegerEmbedding]
  have hprod : Poly (Γ.all fun i => Fin (n i) → ℚ) fun u => periodIdealPairing (T u.1) (b u.1) u.2.1 := by
    apply Poly.lam en.weaken
    exact periodProduct_poly hT.weaken.weaken (hb.weaken.weaken.app Poly.var) Poly.var.weaken
  exact Poly.zcomap_rat z zz hX hprod injective (fun _ => .of_finite)

variable {p n : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ F} {A : Fin n → Finset (ZMod p)}

private theorem writtenPeriodInteger_iff (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ F θ A)
    (a : Fin n → ℚ) :
    θ.equivFun.symm a ∈ (1 : FractionalIdealOf F) ↔ ∃ z : Fin n → ℤ, ∀ j, (z j : ℚ) = a j := by
  rw [← isIntegral_iff_mem_one, periodIntegralExpansion hz pres]
  simp only [← θ.equivFun_symm_apply]
  constructor
  · rintro ⟨z,e,_⟩
    exact ⟨z, congrFun (θ.equivFun.symm.injective e)⟩
  · rintro ⟨z,e⟩
    refine ⟨z, congrArg θ.equivFun.symm (funext e), ?_⟩
    intro w hw
    have h := θ.equivFun.symm.injective hw
    funext j
    exact_mod_cast (congrFun h j).trans (e j).symm

private theorem periodIntegralPairing_iff (hz : IsPrimitiveRoot ζ p)
    (pres : IsPeriodPresentation ζ F θ A) (size : ∀ i, (A i).card = finrank F K)
    (b : Fin n → Fin n → ℚ) (x : Fin n → ℚ) :
    let T := periodMultiplicationTable p (fun a => (A a).image ZMod.val)
    x ∈ writtenPeriodIdealInverse T b ↔ ∀ j,
      θ.equivFun.symm x * θ.equivFun.symm (b j) ∈ (1 : FractionalIdealOf F) := by
  intro T
  have coord (j : Fin n) : θ.equivFun.symm (periodIdealPairing T b x j) =
      θ.equivFun.symm x * θ.equivFun.symm (b j) := by
    change θ.equivFun.symm (periodProduct T (b j) x) = _
    rw [decode_periodProduct hz pres size, mul_comm]
  simp only [← coord, writtenPeriodInteger_iff hz pres]
  constructor
  · rintro ⟨z,eq⟩ j
    refine ⟨fun k => z (finProdFinEquiv (j,k)), fun k => ?_⟩
    simpa only [periodIntegerEmbedding, LinearMap.coe_mk, AddHom.coe_mk, Nat.cast_one, div_one]
      using congrFun₂ eq j k
  · intro h
    choose c hc using h
    refine ⟨fun q => c (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2, ?_⟩
    funext j k
    simpa only [periodIntegerEmbedding, LinearMap.coe_mk, AddHom.coe_mk, Nat.cast_one, div_one,
      finProdFinEquiv.symm_apply_apply] using hc j k

set_option maxHeartbeats 1700000 in
theorem writtenPeriodIdealInverse_spec (hz : IsPrimitiveRoot ζ p)
    (pres : IsPeriodPresentation ζ F θ A) (size : ∀ i, (A i).card = finrank F K)
    (b : Fin n → Fin n → ℚ) {I : FractionalIdealOf F} (nz : I ≠ 0)
    (basis : Submodule.span ℤ (Set.range fun j => θ.equivFun.symm (b j)) =
      (I : Submodule (𝓞 F) F).restrictScalars ℤ) :
    let T := periodMultiplicationTable p (fun a => (A a).image ZMod.val)
    (writtenPeriodIdealInverse T b).map (θ.equivFun.symm.toLinearMap.restrictScalars ℤ) =
      ((I⁻¹ : FractionalIdealOf F) : Submodule (𝓞 F) F).restrictScalars ℤ := by
  intro T
  ext y
  obtain ⟨x,rfl⟩ := θ.equivFun.symm.surjective y
  have X : θ.equivFun.symm x ∈ (writtenPeriodIdealInverse T b).map
      (θ.equivFun.symm.toLinearMap.restrictScalars ℤ) ↔ x ∈ writtenPeriodIdealInverse T b := by
    rw [Submodule.mem_map]
    exact ⟨fun ⟨z,h,e⟩ => θ.equivFun.symm.injective e ▸ h, fun h => ⟨x,h,rfl⟩⟩
  have pair : x ∈ writtenPeriodIdealInverse T b ↔ ∀ j,
      θ.equivFun.symm x * θ.equivFun.symm (b j) ∈ (1 : FractionalIdealOf F) :=
    periodIntegralPairing_iff hz pres size b x
  rw [X, pair]
  change _ ↔ θ.equivFun.symm x ∈ I⁻¹
  rw [FractionalIdeal.mem_inv_iff nz]
  constructor
  · intro h y hy
    have mem : y ∈ Submodule.span ℤ (Set.range fun j => θ.equivFun.symm (b j)) :=
      basis.ge hy
    clear hy
    induction mem using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨j,rfl⟩ := hw
      exact h j
    | zero => simp
    | add y z _ _ hy hz =>
      rw [mul_add]
      exact Submodule.add_mem (↑(1 : FractionalIdealOf F) : Submodule (𝓞 F) F) hy hz
    | smul c y _ hy =>
      rw [show θ.equivFun.symm x * (c • y) = c • (θ.equivFun.symm x * y) by
        simp [zsmul_eq_mul, mul_left_comm]]
      exact zsmul_mem (K := (↑(1 : FractionalIdealOf F) : Submodule (𝓞 F) F)) hy c
  · intro h j
    exact h _ (basis.le (Submodule.subset_span ⟨j,rfl⟩))

end PrimeFiltration.OneField
