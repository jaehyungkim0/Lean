import PrimeFiltration.PeriodExactVertices
import PrimeFiltration.PeriodResidue
import QL.P01.Exact.Modification

namespace PrimeFiltration.OneField

open QL QL.P01 QL.Approx Matrix Module NumberField Real

/-- The precision used for the elementary modifications at the conductor. -/
def periodExactTolerance (n : ℕ) : ℚ := 1 / (4 * n)

/-- The scheduler's certificate error is below the gap required by
the elementary-modification theorem. -/
theorem periodExactTolerance_lt {p n : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    (hp : 2 < p) (hz : IsPrimitiveRoot ζ p) (θ : Basis (Fin n) ℚ F) :
    (3/16 : ℝ) * (periodExactTolerance n : ℚ) < varpi (periodResiduePrime hp hz F) / 2 := by
  have fieldDim : finrank ℚ F = n := (finrank_eq_card_basis θ).trans (Fintype.card_fin n)
  have npos : 0 < n := fieldDim ▸ (finrank_pos : 0 < finrank ℚ F)
  have l : (1 : ℝ) < log p := by
    have p3 : (3 : ℝ) ≤ p := by exact_mod_cast (by omega : 3 ≤ p)
    exact (lt_log_iff_exp_lt (by positivity)).2 (exp_one_lt_three.trans_le p3)
  unfold varpi periodExactTolerance
  rw [periodResiduePrime_card, fieldDim]
  push_cast
  have nr : (0 : ℝ) < n := by exact_mod_cast npos
  field_simp [nr.ne']
  linarith

variable {p n δ : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ F} {A : Fin n → Finset (ZMod p)} [IsTotallyReal F]

set_option maxHeartbeats 1600000 in
/-- The written vertex selector recovers the exact filtration when fed the
elementary-modification candidates at the checked conductor tolerance. -/
theorem writtenExactVertices_of_modifications (hp : 2 < p) (hz : IsPrimitiveRoot ζ p)
    (pres : IsPeriodPresentation ζ F θ A) (size : ∀ i, (A i).card = finrank F K)
    (x : WrittenLattice n δ) (U : HermitianLattice F (Fin δ)) (hx : IsEncodingOf θ x U)
    (W : List (WrittenSaturated θ U)) :
    let q := periodResiduePrime hp hz F
    ∀ (chains : ∀ S, Finset (U.modif q S).Saturated),
      (∀ S, S ≠ ⊥ → S ≠ ⊤ → ⊥ ∈ chains S ∧ ⊤ ∈ chains S ∧
        ∀ g ≤ U.rank,
          (U.modif q S).polygon g ≤ (U.modif q S).polygonOf (chains S) g + (3/16 : ℝ)*periodExactTolerance n) →
      (∀ Y, U.IsCandidate q chains Y → Y ∈ chainOf WrittenSaturated.read W) →
      let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
      let out := writtenExactVertices T x.2 W
      (out.map WrittenSaturated.read).Pairwise (· < ·) ∧
        ∀ Y, Y ∈ out.map WrittenSaturated.read ↔ U.IsTerm Y := by
  intro q chains precision candidates
  let : q.IsMaximal := periodResiduePrime_isMaximal hp hz F
  have nonneg : 0 ≤ (3 / 16 : ℝ)*periodExactTolerance n := by unfold periodExactTolerance; positivity
  refine writtenExactVertices_spec hz pres size x U hx W ?_
  intro Y term
  exact candidates Y (HermitianLattice.IsTerm.isCandidate nonneg
    (periodExactTolerance_lt hp hz θ) precision term)

end PrimeFiltration.OneField
