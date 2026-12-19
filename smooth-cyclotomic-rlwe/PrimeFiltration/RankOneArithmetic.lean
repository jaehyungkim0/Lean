import PrimeFiltration.QuadraticPSD

/-! Rank-one integral forms from the ordinary trace Gram matrix of the written ideal. -/
namespace PrimeFiltration.RankOne

open OneField QL QL.P01 Matrix Module Finset

abbrev PairQ := Fin 2 → ℚ
abbrev MatQ := Matrix (Fin 2) (Fin 2) ℚ

/-- The semantic part of a written line. A freshly constructed power can be
passed in with any common denominator for the two generators. -/
def Presents {F : Type} [Field F] [NumberField F] (θ : Basis (Fin 2) ℚ F)
    (x : WrittenLattice 2 1) (U : HermitianLattice F (Fin 1)) : Prop :=
  (∀ y, y ∈ U.carrierModule ↔ ∀ i, y i ∈ Submodule.span ℤ (Set.range (idealVector θ x i))) ∧
  U.metric.Over (x.2.map θ.equivFun.symm)

def idealRows (x : WrittenLattice 2 1) : MatQ := fun j k => (x.1 0).2 j k / (x.1 0).1

def trCoord (p : ℕ) (a : PairQ) : ℚ := (periodMulMatrix p a).trace

def gram (p : ℕ) (h : PairQ) (C : MatQ) : MatQ :=
  fun i j => trCoord p (mulCoeff p (mulCoeff p h (C i)) (C j))

/-- A total, rational two-by-two inverse with the usual zero convention on singular matrices. -/
def inv2 (G : MatQ) : MatQ := fun i j =>
  (!![G 1 1, -G 0 1; -G 1 0, G 0 0] : MatQ) i j / (G 0 0 * G 1 1 - G 0 1 * G 1 0)

theorem inv2_eq (G : MatQ) : inv2 G = G⁻¹ := by
  rw [Matrix.inv_def]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [inv2, Matrix.adjugate_fin_two, Matrix.det_fin_two, div_eq_inv_mul]

def rats (z : Fin 2 → ℤ) : PairQ := fun i => (z i : ℚ)
def weights (G : MatQ) (z : Fin 2 → ℤ) : PairQ := (inv2 G) *ᵥ rats z
def coords (C : MatQ) (u : PairQ) : PairQ := fun k => ∑ j, u j * C j k
def functional (p : ℕ) (h : PairQ) (C : MatQ) (z : Fin 2 → ℤ) : PairQ :=
  (p:ℚ) • mulCoeff p h (coords C (weights (gram p h C) z))
def finish (p : ℕ) (h : PairQ) (C : MatQ) (z : Fin 2 → ℤ) : PairQ × ℚ :=
  let w := functional p h C z
  (mulCoeff p w w, (p:ℚ)^2 * (rats z ⬝ᵥ weights (gram p h C) z))

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin 2) ℚ F} {A : Fin 2 → Finset (ZMod p)}

theorem gram_entry (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ F θ A)
    (h : PairQ) (C : MatQ) (i j : Fin 2) :
    gram p h C i j = Algebra.trace ℚ F (θ.equivFun.symm h * θ.equivFun.symm (C i) * θ.equivFun.symm (C j)) := by
  rw [gram, trCoord, periodMulMatrix_correct hz pres, ← Algebra.trace_eq_matrix_trace,
    decodeProduct hz pres, decodeProduct hz pres]

theorem coords_decode (C : MatQ) (u : PairQ) :
    θ.equivFun.symm (coords C u) = ∑ j, u j • θ.equivFun.symm (C j) := by
  have eq : coords C u = ∑ j, u j • C j := by ext k; simp [coords]
  rw [eq, map_sum]; simp only [map_smul]

private theorem trace_linear (h : F) (a : Fin 2 → F) (u : PairQ) (j : Fin 2) :
    Algebra.trace ℚ F (h*(∑ i, u i • a i)*a j) =
      ∑ i, u i * Algebra.trace ℚ F (h*a j*a i) := by
  rw [mul_comm _ (a j), ← mul_assoc, Finset.mul_sum]
  apply (map_sum _ _ _).trans
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_smul_comm, map_smul, smul_eq_mul, mul_comm (a j) h]

theorem gram_quad (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ F θ A)
    (h : PairQ) (C : MatQ) (u : PairQ) :
    u ⬝ᵥ (gram p h C *ᵥ u) = Algebra.trace ℚ F (θ.equivFun.symm h * (θ.equivFun.symm (coords C u))^2) := by
  let y := θ.equivFun.symm (coords C u)
  have exp : y = ∑ i, u i • θ.equivFun.symm (C i) := coords_decode ..
  change _ = Algebra.trace ℚ F (_ * y^2)
  rw [pow_two, ← mul_assoc]; nth_rw 2 [exp]
  rw [Finset.mul_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_smul_comm, map_smul, smul_eq_mul]
  congr 1
  change _ = Algebra.trace ℚ F (θ.equivFun.symm h * θ.equivFun.symm (coords C u) * θ.equivFun.symm (C i))
  rw [coords_decode, trace_linear]
  simp_rw [← gram_entry hz pres h C]
  change (∑ j, gram p h C i j * u j) = ∑ j, u j * gram p h C i j
  exact Finset.sum_congr rfl fun j _ => mul_comm (gram p h C i j) (u j)

theorem weights_pair (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ F θ A)
    (h : PairQ) (C : MatQ) (z : Fin 2 → ℤ) (nonzero : (gram p h C).det ≠ 0) (j : Fin 2) :
    Algebra.trace ℚ F (θ.equivFun.symm h * θ.equivFun.symm (coords C (weights (gram p h C) z)) *
      θ.equivFun.symm (C j)) = z j := by
  rw [coords_decode, trace_linear]
  simp_rw [← gram_entry hz pres h C]
  have e := congrFun (show gram p h C *ᵥ weights (gram p h C) z = rats z by
    rw [weights, inv2_eq, mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr nonzero), one_mulVec]) j
  simpa [mulVec, dotProduct, rats, mul_comm] using e

private theorem trace_self (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ F θ A)
    (h : PairQ) (C : MatQ) (z : Fin 2 → ℤ) (nonzero : (gram p h C).det ≠ 0) :
    let y := θ.equivFun.symm (coords C (weights (gram p h C) z))
    Algebra.trace ℚ F (θ.equivFun.symm h * y^2) = rats z ⬝ᵥ weights (gram p h C) z := by
  let y := θ.equivFun.symm (coords C (weights (gram p h C) z))
  change Algebra.trace ℚ F (θ.equivFun.symm h * y^2) = _
  have exp : y = ∑ i, weights (gram p h C) z i • θ.equivFun.symm (C i) := coords_decode ..
  rw [pow_two, ← mul_assoc]
  nth_rw 2 [exp]
  rw [Finset.mul_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_smul_comm, map_smul, smul_eq_mul, mul_comm]
  have eq := weights_pair hz pres h C z nonzero i
  change Algebra.trace ℚ F (_ * y * _) * _ = _
  rw [eq]; rfl

theorem form_decode (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ F θ A)
    (h : PairQ) (C : MatQ) (z : Fin 2 → ℤ) :
    θ.equivFun.symm (finish p h C z).1 =
    ((p:F) * (θ.equivFun.symm h * θ.equivFun.symm (coords C (weights (gram p h C) z))))^2 := by
  rw [finish, decodeProduct hz pres, functional, θ.equivFun.symm.map_smul, decodeProduct hz pres]
  simp [Algebra.smul_def, pow_two]

theorem scale_decode (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ F θ A)
    (h : PairQ) (C : MatQ) (z : Fin 2 → ℤ) (nonzero : (gram p h C).det ≠ 0) :
    (finish p h C z).2 = (p:ℚ)^2 * Algebra.trace ℚ F
      (θ.equivFun.symm h * (θ.equivFun.symm (coords C (weights (gram p h C) z)))^2) := by
  rw [trace_self hz pres h C z nonzero]; rfl

/-- The square of the computed functional is integer-valued on the full projective line. -/
theorem form_values (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ F θ A)
    (x : WrittenLattice 2 1) (U : HermitianLattice F (Fin 1)) (enc : Presents θ x U)
    (z : Fin 2 → ℤ) (nonzero : (gram p (x.2 0 0) (idealRows x)).det ≠ 0)
    (u : Fin 1 → F) (hu : u ∈ U.carrierModule) (v : Fin 1 → F) (hv : v ∈ U.carrierModule) :
    IsIntegral ℤ (u 0 * θ.equivFun.symm (finish p (x.2 0 0) (idealRows x) z).1 * v 0) := by
  let h := x.2 0 0
  let C := idealRows x
  let a := θ.equivFun.symm h * θ.equivFun.symm (coords C (weights (gram p h C) z))
  have integralTrace (t : Fin 1 → F) (ht : t ∈ U.carrierModule) :
      IsIntegral ℤ (Algebra.trace ℚ F (a*t 0)) := by
    have mem := (enc.1 t).mp ht 0
    generalize heq : t 0 = s at mem ⊢
    clear heq
    induction mem using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i,rfl⟩ := hy
      exact (weights_pair hz pres h C z nonzero i) ▸ isIntegral_intCast _
    | zero => simpa only [mul_zero, map_zero] using (isIntegral_zero : IsIntegral ℤ (0:ℚ))
    | add b c _ _ hb hc => simpa only [mul_add, map_add] using hb.add hc
    | smul k b _ hb => rw [mul_smul_comm, map_zsmul, zsmul_eq_mul]; exact ((isIntegral_intCast k : IsIntegral ℤ (k:ℚ)).mul hb)
  have int (t : Fin 1 → F) (ht : t ∈ U.carrierModule) : IsIntegral ℤ ((p:F)*(a*t 0)) := by
    apply clearIntermediateTraceDual hz
    intro y hy
    have ht' := U.carrierModule.smul_mem (⟨y,hy⟩ : NumberField.RingOfIntegers F) ht
    convert integralTrace _ ht' using 2
    change (a * t 0) * y = a * (y * t 0)
    ring
  rw [form_decode hz pres]
  convert (int u hu).mul (int v hv) using 1
  dsimp only [a,h,C]; ring

end PrimeFiltration.RankOne
