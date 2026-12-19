import PrimeFiltration.PeriodTowerDepth
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots

namespace PrimeFiltration.OneField

open QL Module NumberField Algebra

/-- The canonical field of degree dividing half the conductor degree is
totally real. -/
theorem periodTowerField_totalReal {p d : ℕ} [Fact p.Prime] (hp : 2 < p)
    (K : Type) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
    (dvd : d ∣ (p-1)/2) :
    IsTotallyReal (periodTowerField p K d) := by
  let : IsCMField K := IsCyclotomicExtension.Rat.isCMField K (S := {p}) ⟨p, by simp, hp⟩
  let R := maximalRealSubfield K
  let F : IntermediateField ℚ K := R.toIntermediateField (fun r => by
    rw [eq_ratCast]
    exact SubfieldClass.ratCast_mem R r)
  have h := finrank_mul_finrank ℚ F K
  have dim : finrank ℚ K = p-1 := by
    rw [IsCyclotomicExtension.finrank (n := p) (K := ℚ) (L := K)
      (Polynomial.cyclotomic.irreducible_rat (Fact.out : p.Prime).pos), Nat.totient_prime Fact.out]
  have two : finrank F K = 2 := IsQuadraticExtension.finrank_eq_two R K
  rw [dim,two] at h
  have fdim : finrank ℚ F = (p-1)/2 := by omega
  have incl : periodTowerField p K d ≤ F := periodTowerField_le_of_dvd F (fdim.symm ▸ dvd)
  let : Algebra (periodTowerField p K d) R := (IntermediateField.inclusion incl).toRingHom.toAlgebra
  exact IsTotallyReal.of_algebra (periodTowerField p K d) R

/-- Mathlib's split-field algebra instance and its canonical rational
algebra instance agree by uniqueness. -/
theorem periodCyclotomicField_rat (p : ℕ) : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) := by
  let a : Algebra ℚ (CyclotomicField p ℚ) := CyclotomicField.instAlgebra p ℚ ℚ
  let b : Algebra ℚ (CyclotomicField p ℚ) := inferInstance
  have ex : @IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) _ _ a := by
    let : Algebra ℚ (CyclotomicField p ℚ) := a
    infer_instance
  have eq : a = b := Subsingleton.elim _ _
  change @IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) _ _ b
  rw [← eq]
  exact ex

instance (p : ℕ) : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) := periodCyclotomicField_rat p

/-- A proof-facing period presentation for the fixed cyclotomic model.
The computation reads only the resulting written cell list. -/
theorem periodCanonicalTowerPresentation {p d : ℕ} [Fact p.Prime] (hp : 2 < p)
    (dvd : d ∣ (p-1)/2) :
    let K := CyclotomicField p ℚ
    let ζ := IsCyclotomicExtension.zeta p ℚ K
    let F := periodTowerField p K d
    ∃ θ : Basis (Fin d) ℚ F, ∃ A : Fin d → Finset (ZMod p),
      IsPeriodPresentation ζ F θ A ∧ (∀ j, (A j).card = finrank F K) ∧
      writeCells A = periodTowerCells p d := by
  intro K ζ F
  let : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let : IsTotallyReal F := periodTowerField_totalReal hp K dvd
  have even := even_iff_two_dvd.1 (Nat.Prime.even_sub_one Fact.out hp.ne')
  have dv := dvd.trans (show (p-1)/2 ∣ p-1 from ⟨2,(Nat.div_mul_cancel even).symm⟩)
  obtain ⟨θ,pres,sizes,cells⟩ := periodTowerCells_spec (IsCyclotomicExtension.zeta_spec p ℚ K) dv
  exact ⟨θ,periodTowerCellFamily dv,pres,sizes,cells⟩

end PrimeFiltration.OneField
