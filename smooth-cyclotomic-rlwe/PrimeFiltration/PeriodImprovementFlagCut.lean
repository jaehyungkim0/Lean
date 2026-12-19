import PrimeFiltration.PeriodImprovementFlagCoordinates
import PrimeFiltration.PeriodImprovementEndpointRank

namespace PrimeFiltration.OneField

open QL QL.Shape QL.Maps QL.Weyl Matrix NumberField Module

/-- The written exterior multiplication matrix for a Plücker vector. -/
def writtenFlagWedge {n δ g : ℕ} (ξ : IndexSubset δ g → Fin n → ℚ) :
    IndexSubset δ (g+1) → Fin δ → Fin n → ℚ :=
  fun a b k => periodRatLinear
    (Matrix.of fun (v : IndexSubset δ (g+1) × Fin δ) (S : IndexSubset δ g) =>
      (shuffle {v.2} S.1 v.1.1 : ℚ)) ξ (a,b) k

def writtenFlagEquation {n δ g : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (ξ : IndexSubset δ g → Fin n → ℚ) :
    (Fin δ → Fin n → ℚ) →ₗ[ℤ] (IndexSubset δ (g+1) → Fin n → ℚ) :=
  LinearMap.pi fun a => periodWrittenDot T (writtenFlagWedge ξ a)

/-- Return the exact intersection of the original lattice with the
exterior-power kernel. -/
def writtenFlagCut {n δ g : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (X : Submodule ℤ (Fin δ → Fin n → ℚ)) (ξ : IndexSubset δ g → Fin n → ℚ) :
    Submodule ℤ (Fin δ → Fin n → ℚ) :=
  X ⊓ LinearMap.ker (writtenFlagEquation T ξ)

variable {n r δ g p m : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {E : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ E} {A : Fin n → Finset (ZMod p)}

theorem writtenFlagCut_mem (hz : IsPrimitiveRoot ζ p)
    (pres : IsPeriodPresentation ζ E θ A) (size : ∀ i, (A i).card = finrank E K)
    (X : Submodule ℤ (Fin δ → Fin n → ℚ)) (ξ : IndexSubset δ g → Fin n → ℚ)
    (x : Fin δ → Fin n → ℚ) :
    let T := periodMultiplicationTable p (fun a => (A a).image ZMod.val)
    x ∈ writtenFlagCut T X ξ ↔ x ∈ X ∧
      (fun b => θ.equivFun.symm (x b)) ∈ wedgeKer (fun S => θ.equivFun.symm (ξ S)) := by
  classical
  intro T
  let σ := fun S => θ.equivFun.symm (ξ S)
  let L := Matrix.of fun (a : IndexSubset δ (g+1)) b => ∑ S : IndexSubset δ g,
    (shuffle {b} S.1 a.1 : E) * σ S
  let u := fun b => θ.equivFun.symm (x b)
  have coeff (a : IndexSubset δ (g+1)) :
      (fun b => θ.equivFun.symm (writtenFlagWedge ξ a b)) = L a := by
    funext b
    have h := congrFun (decode_periodRatLinear (E := E) θ
      (Matrix.of fun (v : IndexSubset δ (g+1) × Fin δ) (S : IndexSubset δ g) =>
        (shuffle {v.2} S.1 v.1.1 : ℚ)) ξ) (a,b)
    have eq : writtenFlagWedge ξ a b = periodRatLinear
        (Matrix.of fun (v : IndexSubset δ (g+1) × Fin δ) (S : IndexSubset δ g) =>
          (shuffle {v.2} S.1 v.1.1 : ℚ)) ξ (a,b) := rfl
    rw [eq]
    simpa only [L, σ, mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply, Rat.cast_intCast] using h
  have dots (a : IndexSubset δ (g+1)) :
      θ.equivFun.symm (writtenFlagEquation T ξ x a) = (L *ᵥ u) a := by
    change θ.equivFun.symm (periodWrittenDot T (writtenFlagWedge ξ a) x) = _
    rw [periodWrittenDot_apply, decode_periodDotProduct hz pres size, coeff]
    rfl
  change x ∈ X ∧ writtenFlagEquation T ξ x = 0 ↔ x ∈ X ∧ L *ᵥ u = 0
  apply and_congr_right
  intro _
  constructor
  · intro h
    funext i
    have hi := congrFun h i
    change writtenFlagEquation T ξ x i = (0 : Fin n → ℚ) at hi
    exact (dots i).symm.trans ((congrArg θ.equivFun.symm hi).trans θ.equivFun.symm.map_zero)
  · intro h
    funext i
    apply θ.equivFun.symm.injective
    change θ.equivFun.symm (writtenFlagEquation T ξ x i) = θ.equivFun.symm 0
    rw [dots, h, map_zero]
    rfl

theorem writtenFlagCut_map (hz : IsPrimitiveRoot ζ p)
    (pres : IsPeriodPresentation ζ E θ A) (size : ∀ i, (A i).card = finrank E K)
    (U : HermitianLattice E (Fin δ)) (X : Submodule ℤ (Fin δ → Fin n → ℚ))
    (decode : X.map (periodReadTableau θ (Equiv.refl _)) = U.carrierModule.restrictScalars ℤ)
    (hg : g ≤ δ) (e : Fin r ≃ SST (m • ω δ g)) (y : Fin r → Fin n → ℚ)
    (pivot : writtenFlagCoordinate e y
      (lastTab m (writtenFlagFirstColumn hg e y) (writtenFlagFirstColumn hg e y)) ≠ 0) :
    let T := periodMultiplicationTable p (fun a => (A a).image ZMod.val)
    (writtenFlagCut T X (writtenFlagRatios hg T e y)).map (periodReadTableau θ (Equiv.refl _)) =
      (U.intersection (Maps.under hg (periodReadTableau θ e y))).restrictScalars ℤ := by
  intro T
  let read := periodReadTableau θ (Equiv.refl (Fin δ))
  let ξ := writtenFlagRatios hg T e y
  have eq : wedgeKer (fun S => θ.equivFun.symm (ξ S)) = Maps.under hg (periodReadTableau θ e y) := by
    unfold Maps.under
    rw [writtenFlagRatios_eq hz pres size hg e y pivot]
  have mem (u : Fin δ → Fin n → ℚ) : u ∈ writtenFlagCut T X ξ ↔
      u ∈ X ∧ read u ∈ Maps.under hg (periodReadTableau θ e y) := by
    have test : u ∈ writtenFlagCut T X ξ ↔ u ∈ X ∧ read u ∈ wedgeKer (fun S => θ.equivFun.symm (ξ S)) :=
      writtenFlagCut_mem hz pres size X ξ u
    rw [test, eq]
  ext v
  constructor
  · rintro ⟨u,hu,rfl⟩
    obtain ⟨xu,cut⟩ := (mem u).1 hu
    have carrier : read u ∈ X.map read := ⟨u,xu,rfl⟩
    rw [decode] at carrier
    exact ⟨carrier,cut⟩
  · rintro ⟨carrier,cut⟩
    have mapped : v ∈ X.map read := by
      rw [decode]
      exact carrier
    obtain ⟨u,xu,rfl⟩ := mapped
    exact ⟨u,(mem u).2 ⟨xu,cut⟩,rfl⟩

end PrimeFiltration.OneField
