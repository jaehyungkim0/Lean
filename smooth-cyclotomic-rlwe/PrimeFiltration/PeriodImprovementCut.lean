import PrimeFiltration.PeriodImprovementPlaneCoverage
import PrimeFiltration.PeriodImprovementPullbackGeometry

namespace PrimeFiltration.OneField

open QL QL.RankTwo Matrix NumberField Module

/-- The equation of the pullback of the written slope line. -/
def writtenImprovementEquation {n r : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (ξ χ : Fin r → Fin n → ℚ) (z : Fin n → ℚ) : Fin r → Fin n → ℚ :=
  ξ - periodWrittenFieldScale T z χ

def periodWrittenDot {n r : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (f : Fin r → Fin n → ℚ) : (Fin r → Fin n → ℚ) →ₗ[ℤ] (Fin n → ℚ) :=
  (∑ i : Fin r, (periodRegular T (f i)).mulVecLin.comp (LinearMap.proj i)).restrictScalars ℤ

/-- Keep exactly the vectors in the current written module satisfying the
new field-valued line equation. -/
def writtenImprovementCut {n r : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (X : Submodule ℤ (Fin r → Fin n → ℚ)) (ξ χ : Fin r → Fin n → ℚ) (z : Fin n → ℚ) :
    Submodule ℤ (Fin r → Fin n → ℚ) :=
  X ⊓ LinearMap.ker (periodWrittenDot T (writtenImprovementEquation T ξ χ z))

theorem periodWrittenDot_apply {n r : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (f x : Fin r → Fin n → ℚ) : periodWrittenDot T f x = periodDotProduct T f x := by
  simp [periodWrittenDot, periodDotProduct, periodProduct]

theorem writtenImprovementCut_poly {Γ : Ctx} {n r : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {X : ∀ i, Submodule ℤ (Fin (r i) → Fin (n i) → ℚ)}
    {ξ χ : ∀ i, Fin (r i) → Fin (n i) → ℚ} {z : ∀ i, Fin (n i) → ℚ}
    (hn : PolyU Γ n) (hr : PolyU Γ r) (hT : Poly Γ T) (hX : Poly Γ X) (hfg : ∀ i, (X i).FG)
    (hξ : Poly Γ ξ) (hχ : Poly Γ χ) (hz : Poly Γ z) :
    Poly Γ fun i => writtenImprovementCut (T i) (X i) (ξ i) (χ i) (z i) := by
  have zero : Poly Γ fun i => (0 : Fin (n i) → ℚ) :=
    Poly.lam (PolyEnum.fin hn) (Poly.const (0 : ℚ))
  have zeroX : Poly Γ fun i => (0 : Fin (r i) → Fin (n i) → ℚ) :=
    Poly.lam (PolyEnum.fin hr) zero.weaken
  have equation : Poly Γ fun i => writtenImprovementEquation (T i) (ξ i) (χ i) (z i) :=
    periodWrittenVectorSub_poly hn hr hξ (periodWrittenFieldScale_poly hr hT hz hχ)
  refine Poly.zinf_ker zero hX ?_ hfg zeroX
  change Poly (Γ.all fun i => Fin (r i) → Fin (n i) → ℚ) fun i => periodWrittenDot (T i.1)
    (writtenImprovementEquation (T i.1) (ξ i.1) (χ i.1) (z i.1)) i.2.1
  let Δ := Γ.all fun i => Fin (r i) → Fin (n i) → ℚ
  have var : Poly Δ fun i => i.2.1 := Poly.var
  have h := periodDotProduct_poly hn.weaken hr.weaken hT.weaken equation.weaken var
  exact h.congr fun i => (periodWrittenDot_apply _ _ _).symm

variable {p n r : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {E : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ E} {A : Fin n → Finset (ZMod p)}

theorem writtenImprovementCut_mem (hz : IsPrimitiveRoot ζ p)
    (pres : IsPeriodPresentation ζ E θ A) (size : ∀ i, (A i).card = finrank E K)
    (X : Submodule ℤ (Fin r → Fin n → ℚ)) (ξ χ : Fin r → Fin n → ℚ)
    (z : Fin n → ℚ) (x : Fin r → Fin n → ℚ) :
    let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
    let read (q : Fin r → Fin n → ℚ) := fun i => θ.equivFun.symm (q i)
    x ∈ writtenImprovementCut T X ξ χ z ↔ x ∈ X ∧
      periodPlaneMap (read ξ) (read χ) *ᵥ read x ∈ Submodule.span E {![θ.equivFun.symm z, 1]} := by
  intro T read
  change _ ∧ periodWrittenDot T (writtenImprovementEquation T ξ χ z) x = 0 ↔ _
  rw [periodWrittenDot_apply, periodPlaneMap_span_iff]
  have eq : read (writtenImprovementEquation T ξ χ z) = read ξ - θ.equivFun.symm z • read χ := by
    funext i
    change θ.equivFun.symm (ξ i - periodProduct T z (χ i)) = _
    rw [map_sub, decode_periodProduct hz pres size]
    rfl
  let f := writtenImprovementEquation T ξ χ z
  have dot : θ.equivFun.symm (periodDotProduct T f x) = read f ⬝ᵥ read x :=
    decode_periodDotProduct hz pres size f x
  rw [show writtenImprovementEquation T ξ χ z = f from rfl, ← eq, ← dot]
  exact and_congr_right fun _ => ⟨fun h => h ▸ map_zero _, fun h => θ.equivFun.symm.injective (h.trans (map_zero _).symm)⟩

end PrimeFiltration.OneField
