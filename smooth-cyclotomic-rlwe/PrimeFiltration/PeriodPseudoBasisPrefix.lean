import PrimeFiltration.PeriodIdealInverseGroup
import PrimeFiltration.PeriodImprovementEndpointRank
import QL.P01.Data.Input.Basic

namespace PrimeFiltration.OneField

open QL QL.P01 Matrix Module NumberField

/-- Coordinate prefix filtration on the input module. These independent
intersections avoid repeatedly changing the generating matrix. -/
def periodPrefixProjection (R V : Type) [Semiring R] [AddCommMonoid V] [Module R V]
    {δ : ℕ} (k : ℕ) : (Fin δ → V) →ₗ[R] (Fin δ → V) :=
  LinearMap.pi fun i => if k ≤ i.val then LinearMap.proj i else 0

def periodPrefix {R V : Type} [Semiring R] [AddCommMonoid V] [Module R V]
    {δ : ℕ} (Y : Submodule R (Fin δ → V)) (k : ℕ) : Submodule R (Fin δ → V) :=
  Y ⊓ LinearMap.ker (periodPrefixProjection R V k)

theorem periodPrefix_mem {R V : Type} [Semiring R] [AddCommMonoid V] [Module R V]
    {δ k : ℕ} {Y : Submodule R (Fin δ → V)} {a : Fin δ → V} :
    a ∈ periodPrefix Y k ↔ a ∈ Y ∧ ∀ i, k ≤ i.val → a i = 0 := by
  have e (i : Fin δ) : periodPrefixProjection R V k a i = if k ≤ i.val then a i else 0 := by
    unfold periodPrefixProjection
    rw [LinearMap.pi_apply]
    split_ifs <;> rfl
  simp only [periodPrefix, Submodule.mem_inf, LinearMap.mem_ker, funext_iff, Pi.zero_apply, e]
  refine and_congr_right fun _ => ⟨fun h i hi => by simpa only [ite_eq_left hi] using h i, ?_⟩
  intro h i
  by_cases hi : k ≤ i.val
  · simp only [ite_eq_left hi, h i hi]
  · simp only [ite_eq_right hi]

/-- The written integer prefix groups decode to the intrinsic module
intersections for any lattice represented by the input group. -/
theorem periodPrefix_map {n δ : ℕ} {F : Type} [Field F] [NumberField F]
    (θ : Basis (Fin n) ℚ F) {X : Submodule ℤ (Fin δ → Fin n → ℚ)}
    {Y : Submodule (𝓞 F) (Fin δ → F)}
    (hx : X.map (periodReadTableau θ (Equiv.refl (Fin δ))) = Y.restrictScalars ℤ)
    (k : ℕ) :
    (periodPrefix X k).map (periodReadTableau θ (Equiv.refl (Fin δ))) =
      (periodPrefix Y k).restrictScalars ℤ := by
  let read := periodReadTableau θ (Equiv.refl (Fin δ))
  ext y
  obtain ⟨x, rfl⟩ : ∃ x, read x = y :=
    ⟨fun i => θ.equivFun (y i), funext fun i => θ.equivFun.symm_apply_apply (y i)⟩
  have mem₁ : read x ∈ (periodPrefix X k).map read ↔ x ∈ periodPrefix X k :=
    ⟨fun h => by
      obtain ⟨z,hz,e⟩ := Submodule.mem_map.1 h
      exact periodReadTableau_injective θ (Equiv.refl _) e ▸ hz,
      fun h => ⟨x,h,rfl⟩⟩
  have mem₂ : x ∈ X ↔ read x ∈ Y := by
    rw [← Submodule.restrictScalars_mem ℤ Y, ← hx]
    exact ⟨fun h => ⟨x,h,rfl⟩, fun h => by
      obtain ⟨z,hz,e⟩ := Submodule.mem_map.1 h
      exact periodReadTableau_injective θ (Equiv.refl _) e ▸ hz⟩
  change read x ∈ (periodPrefix X k).map read ↔ read x ∈ periodPrefix Y k
  rw [mem₁, periodPrefix_mem, periodPrefix_mem, mem₂]
  refine and_congr_right fun _ => forall_congr' fun i => imp_congr_right fun _ => ?_
  change x i = 0 ↔ θ.equivFun.symm (x i) = 0
  rw [← map_zero θ.equivFun.symm, θ.equivFun.symm.injective.eq_iff]

/-- The projected fractional ideal for one coordinate of the prefix. -/
noncomputable def periodPrefixIdeal {δ : ℕ} {F : Type} [Field F] [NumberField F]
    (Y : Submodule (𝓞 F) (Fin δ → F)) (i : Fin δ) : FractionalIdealOf F :=
  idealOf ((periodPrefix Y (i.val+1)).map (LinearMap.proj i))

theorem periodPrefixIdeal_eq {δ : ℕ} {F : Type} [Field F] [NumberField F]
    {Y : Submodule (𝓞 F) (Fin δ → F)} (fg : Y.FG) (i : Fin δ) :
    (periodPrefixIdeal Y i : Submodule (𝓞 F) F) =
      (periodPrefix Y (i.val+1)).map (LinearMap.proj i) :=
  coe_idealOf ((fg.of_le inf_le_left).map _)

/-- The input subgroup projection is the additive group of the intrinsic
fractional ideal at that coordinate. -/
theorem periodPrefixIdeal_map {n δ : ℕ} {F : Type} [Field F] [NumberField F]
    (θ : Basis (Fin n) ℚ F) {X : Submodule ℤ (Fin δ → Fin n → ℚ)}
    {Y : Submodule (𝓞 F) (Fin δ → F)}
    (hx : X.map (periodReadTableau θ (Equiv.refl (Fin δ))) = Y.restrictScalars ℤ)
    (fg : Y.FG) (i : Fin δ) :
    ((periodPrefix X (i.val+1)).map (LinearMap.proj i)).map (θ.equivFun.symm.toLinearMap.restrictScalars ℤ) =
      ((periodPrefixIdeal Y i : FractionalIdealOf F) : Submodule (𝓞 F) F).restrictScalars ℤ := by
  rw [periodPrefixIdeal_eq fg, ← Submodule.map_comp]
  rw [show (θ.equivFun.symm.toLinearMap.restrictScalars ℤ).comp (LinearMap.proj i) =
    ((LinearMap.proj i : (Fin δ → F) →ₗ[𝓞 F] F).restrictScalars ℤ).comp
      (periodReadTableau θ (Equiv.refl (Fin δ))) from rfl]
  rw [Submodule.map_comp, periodPrefix_map θ hx]
  rfl

end PrimeFiltration.OneField
