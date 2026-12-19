import PrimeFiltration.PeriodResidueKernelRows
import PrimeFiltration.PeriodFiltrationRows
import QL.Algo.Field.Order.Products
import Mathlib.RingTheory.Ideal.Maps

namespace PrimeFiltration.OneField

open QL QL.P01 Matrix Module NumberField
open scoped nonZeroDivisors

/-- Integer-group generators of the product of the residue prime and
the original written lattice. -/
noncomputable def writtenPeriodResidueLattice {n δ : ℕ} (p : ℕ) (counts : Fin n → ℕ)
    (T : Fin n → Fin n → Fin n → ℚ) (x : WrittenLattice n δ) :
    Submodule ℤ (Fin δ → Fin n → ℚ) :=
  Submodule.span ℤ (Set.range fun a : (Fin n ⊕ Unit) × Fin (δ*n) =>
    fun j => periodProduct T (fun k => periodResidueKernelRows p counts a.1 k) (periodParentRows x a.2 j))

variable {p n δ : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ F} {A : Fin n → Finset (ZMod p)}

set_option maxHeartbeats 2000000 in
theorem writtenPeriodResidueLattice_map (hp : 2 < p) (hz : IsPrimitiveRoot ζ p)
    (pres : IsPeriodPresentation ζ F θ A) (size : ∀ i, (A i).card = finrank F K)
    {x : WrittenLattice n δ} {U : HermitianLattice F (Fin δ)} (hx : IsEncodingOf θ x U) :
    let q := periodResiduePrime hp hz F
    let T := periodMultiplicationTable p (fun a => (A a).image ZMod.val)
    (writtenPeriodResidueLattice p (fun a => (A a).card) T x).map
      (periodReadTableau θ (Equiv.refl (Fin δ))) = (q • U.carrierModule).restrictScalars ℤ := by
  intro q T
  let read := periodReadTableau θ (Equiv.refl (Fin δ))
  let qrow (a : Fin n ⊕ Unit) := θ.equivFun.symm (fun k =>
    (periodResidueKernelRows p (fun a => (A a).card) a k : ℚ))
  let brow (a : Fin (δ*n)) := read (periodParentRows x a)
  have b : Submodule.span ℤ (Set.range brow) = U.carrierModule.restrictScalars ℤ := by
    have e : writtenLatticeCarrier x = Submodule.span ℤ (Set.range (periodParentRows x)) := by
      unfold writtenLatticeCarrier
      refine congrArg (Submodule.span ℤ) ?_
      ext z
      constructor
      · rintro ⟨j,rfl⟩
        exact ⟨finProdFinEquiv j, by simp [periodParentRows]⟩
      · rintro ⟨j,rfl⟩
        exact ⟨finProdFinEquiv.symm j, rfl⟩
    have t := writtenLatticeCarrier_map θ (Equiv.refl _) x U hx.2.1
    rw [e, Submodule.map_span, ← Set.range_comp] at t
    exact t
  let Q := (q : FractionalIdealOf F)
  have qrows : Submodule.span ℤ (Set.range qrow) = NumberFields.grp Q :=
    (periodResidueKernelRows_span hp hz pres).symm
  have base : Submodule.span ℤ (Set.range fun a : (Fin n ⊕ Unit) × Fin (δ*n) => qrow a.1 • brow a.2) =
      ((Q : Submodule (𝓞 F) F) • U.carrierModule).restrictScalars ℤ :=
    span_smul_eq qrows (span_eq_of_span_int b)
  have eq : ((Q : Submodule (𝓞 F) F) • U.carrierModule) = q • U.carrierModule := by
    have frac : (Q : Submodule (𝓞 F) F) = Submodule.map (Algebra.linearMap (𝓞 F) F) (q : Submodule (𝓞 F) (𝓞 F)) := by
      ext v
      exact FractionalIdeal.mem_coeIdeal (S := (𝓞 F)⁰)
    rw [frac]
    apply le_antisymm
    · intro z hz
      refine Submodule.smul_induction_on (p := fun y => y ∈ q • U.carrierModule) hz ?_ (fun _ _ => Submodule.add_mem _)
      intro a ha v hv
      obtain ⟨w,hw,rfl⟩ := Submodule.mem_map.1 ha
      exact Submodule.smul_mem_smul hw hv
    · intro z hz
      refine Submodule.smul_induction_on
        (p := fun y => y ∈ (Submodule.map (Algebra.linearMap (𝓞 F) F)
          (q : Submodule (𝓞 F) (𝓞 F))) • U.carrierModule) hz ?_ (fun _ _ => Submodule.add_mem _)
      intro a ha v hv
      exact Submodule.smul_mem_smul (Submodule.mem_map.2 ⟨a,ha,rfl⟩) hv
  rw [eq] at base
  unfold writtenPeriodResidueLattice
  rw [Submodule.map_span, ← Set.range_comp, ← base]
  apply congrArg (Submodule.span ℤ)
  apply congrArg Set.range
  funext a j
  exact decode_periodProduct hz pres size _ _

end PrimeFiltration.OneField
