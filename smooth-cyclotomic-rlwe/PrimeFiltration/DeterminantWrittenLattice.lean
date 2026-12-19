import PrimeFiltration.DeterminantWeyl

namespace PrimeFiltration.RankOne
open QL QL.P01 NumberField Matrix Module

/-- Read the project input format by dividing each ideal numerator row by its
written common denominator. -/
def readPseudoBasis {r : ℕ} (x : WrittenLattice 2 r) : WrittenPseudoBasis r :=
  (fun i j t => (x.1 i).2 j t / (x.1 i).1, x.2)

theorem readPseudoBasis_presents {E : Type} [Field E] [NumberField E] [IsTotallyReal E] {r : ℕ}
    {θ : Basis (Fin 2) ℚ E} {x : WrittenLattice 2 r} {U : LatData E (Fin r)}
    (hx : IsEncodingOf θ x U.lat) : PresentsPseudoBasis (θ := θ) (readPseudoBasis x) U := by
  constructor
  · intro i
    ext t
    have h := hx.2.1 (Pi.single i t)
    change (Pi.single i t ∈ directSumOfIdeals U.ideal ↔ _) at h
    rw [mem_directSumOfIdeals] at h
    change t ∈ Submodule.span ℤ (Set.range (idealVector θ x i)) ↔ t ∈ U.ideal i
    constructor
    · intro ht
      have all := h.mpr (fun j => by
        obtain rfl | ne := eq_or_ne j i
        · simpa using ht
        · rw [Pi.single_eq_of_ne ne]
          exact Submodule.zero_mem _)
      simpa using all i
    · intro ht
      have all := h.mp (fun j => by
        obtain rfl | ne := eq_or_ne j i
        · simpa using ht
        · rw [Pi.single_eq_of_ne ne]
          exact Submodule.zero_mem _)
      simpa using all i
  · obtain ⟨v⟩ : Nonempty (Place E) := inferInstance
    ext i j
    exact v.injective (congrFun₂ ((hx.2.2 v).symm.trans (U.over v)) i j)

theorem readPseudoBasis_poly {Γ : Ctx} {x : Γ.ι → WrittenLattice 2 4} (hx : Poly Γ x) :
    Poly Γ fun i => readPseudoBasis (x i) := by
  apply Poly.mk _ hx.snd
  apply Poly.lam PolyEnum.const
  apply Poly.lam PolyEnum.const
  apply Poly.lam PolyEnum.const
  poly

abbrev WrittenDeterminantBatchInput := ℕ × WrittenLattice 2 4 × UnaryNumber

def ValidWrittenDeterminantBatch (b : WrittenDeterminantBatchInput) : Prop :=
  ValidDeterminantBatch (b.1, readPseudoBasis b.2.1, b.2.2)

theorem writtenDeterminantBatch_from_input :
    let data := fun i : {b : WrittenDeterminantBatchInput // ValidWrittenDeterminantBatch b} => i.val
    Poly (.given data) fun i => determinantBatch i.1.1 (readPseudoBasis i.1.2.1) i.1.2.2.n := by
  intro data
  have b : Poly (.given data) data := Poly.given
  have cutoff := b.snd.snd.un_n
  have y := determinantInput_poly b.fst (readPseudoBasis_poly b.snd.fst)
  apply Poly.lam (by poly)
  exact powerTriple_poly b.fst.weaken y.fst.weaken y.snd.weaken
    (Poly.var.un_fin_val cutoff.un_succ.bd.weaken) fun j => j.1.2 j.2

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K} [IsTotallyReal F]
    {θ : Basis (Fin 2) ℚ F} {A : Fin 2 → Finset (ZMod p)}

/-- Encoded pseudo-bases satisfy the whole batch's computational promise. -/
theorem validWrittenDeterminantBatch_of_encoding (hz : IsPrimitiveRoot ζ p)
    (pres : IsPeriodPresentation ζ F θ A) {x : WrittenLattice 2 4} {U : LatData F (Fin 4)}
    (hx : IsEncodingOf θ x U.lat) (D : ℕ) : ValidWrittenDeterminantBatch (p, x, ⟨D⟩) :=
  validDeterminantBatch_of_pseudoBasis hz pres (readPseudoBasis_presents hx) D

/-- Each entry of the encoded-input batch majorizes the corresponding
rectangular Weyl lattice, in its single tableau coordinate. -/
theorem writtenDeterminantBatch_majorized (hz : IsPrimitiveRoot ζ p)
    (pres : IsPeriodPresentation ζ F θ A) {x : WrittenLattice 2 4} {U : LatData F (Fin 4)}
    (hx : IsEncodingOf θ x U.lat) {D : ℕ} (k : Fin (D+1)) (S : NLat F (Fin 1))
    (same : S.toHermitianLattice =
      (U.weyl (k.val • Shape.ω 4 4)).lat.reindex (determinantCoordinate k.val))
    (c : ℝ) (hc : 1 ≤ c) :
    let a := determinantBatch p (readPseudoBasis x) D k
    let m : MForm F (Fin 1) :=
      ⟨formMatrix (θ.equivFun.symm a.1), formMatrix (θ.equivFun.symm a.2.1), a.2.2⟩
    S.IsMajorized m ∧ m.logBound ≤
      2 * (k.val * U.lat.deg) + (2 * Real.log (c * (p : ℝ) * 2 * Real.sqrt (Real.log 8)) + 12) :=
  writtenDeterminant_majorized hz pres (readPseudoBasis_presents hx) k.val S same c hc

end PrimeFiltration.RankOne
