import PrimeFiltration.PeriodModifications
import QL.Algo.Field.Order.Products

namespace PrimeFiltration.OneField

open QL QL.P01 Matrix Module NumberField

/-- Generate the written carrier for a residue modification. The lifted
rows are multiplied by each period to generate their integer span over
the full ring of integers. -/
noncomputable def writtenPeriodModification {p n δ : ℕ} (counts : Fin n → ℕ)
    (T : Fin n → Fin n → Fin n → ℚ) (x : WrittenLattice n δ)
    (M : Matrix (Fin δ) (Fin δ) (ZMod p)) : Submodule ℤ (Fin δ → Fin n → ℚ) :=
  let basis := writtenPeriodResidueBasis p counts T x
  let lift := periodResidueRows basis M
  Submodule.span ℤ (Set.range fun a : Fin n × Fin δ =>
    fun j => periodProduct T (Pi.single a.1 1) (lift a.2 j))
    ⊔ writtenPeriodResidueLattice p counts T x

variable {p n δ : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ F} {A : Fin n → Finset (ZMod p)}

set_option maxHeartbeats 1900000 in
theorem writtenPeriodModification_map (hp : 2 < p) (hz : IsPrimitiveRoot ζ p)
    (pres : IsPeriodPresentation ζ F θ A) (size : ∀ i, (A i).card = finrank F K)
    (x : WrittenLattice n δ) (U : LatData F (Fin δ)) (hx : IsEncodingOf θ x U.lat)
    (M : Matrix (Fin δ) (Fin δ) (ZMod p)) :
    let q := periodResiduePrime hp hz F
    let T := periodMultiplicationTable p (fun a => (A a).image ZMod.val)
    let read := periodReadTableau θ (Equiv.refl (Fin δ))
    let basis := writtenPeriodResidueBasis p (fun a => (A a).card) T x
    let S := periodRowSubspace q U.lat.carrierModule (fun i => read (basis i)) M
    (writtenPeriodModification (fun a => (A a).card) T x M).map read =
      (Residue.preimage q U.lat.carrierModule S).restrictScalars ℤ := by
  intro q T read basis S
  let b i := read (basis i)
  let sb := writtenPeriodResidueBasis_spec hp hz pres size x U hx
  let lift := periodResidueRows basis M
  have R (i : Fin δ) : read (lift i) = periodResidueRows b M i := by
    simp only [lift, periodResidueRows, map_sum, map_nsmul, b]
  have one : Submodule.span ℤ (Set.range θ) =
      (1 : Submodule (𝓞 F) F).restrictScalars ℤ := by
    have spec := (periodIntegerBasis_isIdealBasis hz pres).span_eq
    simpa [NumberFields.grp, FractionalIdeal.coe_one] using spec
  have product : Submodule.span ℤ (Set.range fun a : Fin n × Fin δ =>
      θ a.1 • (periodResidueRows b M a.2)) =
      (Submodule.span (𝓞 F) (Set.range (periodResidueRows b M))).restrictScalars ℤ :=
    span_smul_eq_of_one one rfl
  have w : ((Submodule.span ℤ (Set.range fun a : Fin n × Fin δ =>
      fun j => periodProduct T (Pi.single a.1 1) (lift a.2 j))).map read) =
      (Submodule.span (𝓞 F) (Set.range (periodResidueRows b M))).restrictScalars ℤ := by
    rw [Submodule.map_span, ← Set.range_comp, ← product]
    apply congrArg (Submodule.span ℤ)
    apply congrArg Set.range
    funext a j
    have dst := decode_periodProduct hz pres size (Pi.single a.1 1) (lift a.2 j)
    rw [Basis.equivFun_symm_single] at dst
    rw [← R]
    exact dst
  unfold writtenPeriodModification
  rw [Submodule.map_sup, w, writtenPeriodResidueLattice_map hp hz pres size hx]
  rw [show S = periodRowSubspace q U.lat.carrierModule b M from rfl,
    preimage_periodRowSubspace sb.mem, Submodule.restrictScalars_sup]

end PrimeFiltration.OneField
