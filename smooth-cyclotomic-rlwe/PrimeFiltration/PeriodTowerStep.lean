import PrimeFiltration.PeriodTowerPresentation
import Mathlib.NumberTheory.NumberField.CMField
import QL.Data.Arith.Primes

namespace PrimeFiltration.OneField

open QL Module NumberField Algebra

/-- Turn the public real-embedding premise into the number-field class
used by the relative metric and slope theorems. -/
theorem periodTotalReal_of_places {F : Type} [Field F]
    (h : ∀ w : F →+* ℂ, ∃ v : F →+* ℝ, w = Complex.ofRealHom.comp v) :
    IsTotallyReal F := by
  constructor
  intro w
  rw [InfinitePlace.isReal_iff, ComplexEmbedding.isReal_iff]
  obtain ⟨v,e⟩ := h w.embedding
  rw [e]
  ext a
  simp

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K]

/-- Every real intermediate degree divides half the cyclotomic degree. -/
theorem periodRealDegree_dvd (hp : 2 < p) (F : IntermediateField ℚ K) [IsTotallyReal F] :
    finrank ℚ F ∣ (p-1)/2 := by
  let : IsCMField K := IsCyclotomicExtension.Rat.isCMField K (S := {p}) ⟨p, by simp, hp⟩
  let E := maximalRealSubfield K
  have incl : F.toSubfield ≤ E := NumberField.IsTotallyReal.le_maximalRealSubfield _
  let f : F →+* E := Subfield.inclusion incl
  let : Algebra F E := f.toAlgebra
  let : IsScalarTower ℚ F E := IsScalarTower.of_algHom f.toRatAlgHom
  have e := finrank_mul_finrank ℚ E K
  have Kdim : finrank ℚ K = p-1 := by
    rw [IsCyclotomicExtension.finrank (n := p) (K := ℚ) (L := K)
      (Polynomial.cyclotomic.irreducible_rat (Fact.out : p.Prime).pos), Nat.totient_prime Fact.out]
  rw [IsQuadraticExtension.finrank_eq_two E K, Kdim] at e
  have D : finrank ℚ E = (p-1)/2 := by omega
  exact ⟨finrank F E, D.symm.trans (finrank_mul_finrank ℚ F E).symm⟩

/-- For any proper step, the next child is the field of quotient degree
by the smallest prime divisor. -/
def periodTowerNextDegree (n : ℕ) : ℕ := n / n.minFac

theorem periodTowerNextDegree_poly {Γ : Ctx} {n : Γ.ι → ℕ} (hn : PolyU Γ n) :
    PolyU Γ fun i => periodTowerNextDegree (n i) :=
  hn.un_div hn.un_minFac.toPoly

theorem periodTowerNextDegree_spec {n : ℕ} (n1 : 1 < n) :
    n.minFac.Prime ∧ 0 < periodTowerNextDegree n ∧
    periodTowerNextDegree n < n ∧ periodTowerNextDegree n * n.minFac = n := by
  have prime := Nat.minFac_prime (by omega : n ≠ 1)
  have div := Nat.minFac_dvd n
  have mul : periodTowerNextDegree n * n.minFac = n := Nat.div_mul_cancel div
  have pos : 0 < periodTowerNextDegree n := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, zero_mul] at mul
    omega
  refine ⟨prime,pos,?_,mul⟩
  simpa only [Nat.mul_one, mul] using (Nat.mul_lt_mul_of_pos_left prime.one_lt pos)

/-- An explicitly computed child presentation is nested in the given
upper field and has the asserted relative prime degree. -/
theorem periodTowerNext_spec {ζ : K} (hz : IsPrimitiveRoot ζ p) (hp : 2 < p)
    (L : IntermediateField ℚ K) [IsTotallyReal L] {n : ℕ} (dim : finrank ℚ L = n)
    (n1 : 1 < n) :
    let d := periodTowerNextDegree n
    let F := periodTowerField p K d
    ∃ (incl : F ≤ L) (dvd : d ∣ p-1) (θ : Basis (Fin d) ℚ F),
      IsPeriodPresentation ζ F θ (periodTowerCellFamily dvd) ∧
      (∀ j, (periodTowerCellFamily dvd j).card = finrank F K) ∧
      writeCells (periodTowerCellFamily dvd) = periodTowerCells p d ∧
      (letI : Algebra F L := (IntermediateField.inclusion incl).toRingHom.toAlgebra
       finrank F L = n.minFac) ∧ n.minFac ∣ (p-1)/2 := by
  intro d F
  obtain ⟨prime,pos,_,mul⟩ := periodTowerNextDegree_spec n1
  have dn : d ∣ n := ⟨n.minFac,mul.symm⟩
  have nD : n ∣ (p-1)/2 := dim ▸ periodRealDegree_dvd hp L
  have even := even_iff_two_dvd.1 (Nat.Prime.even_sub_one Fact.out hp.ne')
  have dv : d ∣ p-1 := (dn.trans nD).trans ⟨2,(Nat.div_mul_cancel even).symm⟩
  have incl : F ≤ L := periodTowerField_le_of_dvd L (dim.symm ▸ dn)
  let : Algebra F L := (IntermediateField.inclusion incl).toRingHom.toAlgebra
  let : IsScalarTower ℚ F L := IsScalarTower.of_algHom (IntermediateField.inclusion incl)
  let : FiniteDimensional F L := FiniteDimensional.right ℚ F L
  let : IsTotallyReal F := IsTotallyReal.of_algebra F L
  obtain ⟨θ,hθ,hsize,write⟩ := periodTowerCells_spec hz dv
  have degree := finrank_mul_finrank ℚ F L
  rw [show finrank ℚ F = d from periodTowerField_degree dv, dim, ← mul] at degree
  refine ⟨incl,dv,θ,hθ,hsize,write, Nat.eq_of_mul_eq_mul_left pos degree, ?_⟩
  exact (Nat.minFac_dvd _).trans nD

end PrimeFiltration.OneField
