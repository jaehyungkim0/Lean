import PrimeFiltration.PeriodFieldArithmetic
import QL.LinAlg.Det.Bird

namespace PrimeFiltration.OneField
open QL Matrix Module NumberField
open BirdDet.Spec

abbrev PeriodMatrixAddress (n r : ℕ) := (Fin r × Fin r) × Fin n

/-- One Bird determinant step, expressed as a rational-linear map on the
written entries of the mutable matrix. -/
def periodBirdStep {n r : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (A : Matrix (Fin r) (Fin r) (Fin n → ℚ))
    (x : PeriodMatrixAddress n r → ℚ) (q : PeriodMatrixAddress n r) : ℚ :=
  -(∑ k ∈ Finset.Ioi q.1.1, periodProduct T (A q.1.1 q.1.2) (fun a => x ((k,k),a)) q.2) +
    ∑ k ∈ Finset.Ioi q.1.1, periodProduct T (A k q.1.2) (fun a => x ((q.1.1,k),a)) q.2

def periodBirdLinear {n r : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (A : Matrix (Fin r) (Fin r) (Fin n → ℚ)) :
    (PeriodMatrixAddress n r → ℚ) →ₗ[ℚ] (PeriodMatrixAddress n r → ℚ) where
  toFun := periodBirdStep T A
  map_add' x y := by
    funext q
    simp only [periodBirdStep, periodProduct, Matrix.mulVec, dotProduct, Pi.add_apply, mul_add,
      Finset.sum_add_distrib]
    ring
  map_smul' c x := by
    funext q
    simp only [periodBirdStep, periodProduct, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    simp_rw [mul_left_comm _ c, ← Finset.mul_sum]
    ring

/-- Flattening enables rational matrix powering, so the intermediate
height bound comes from the existing rational matrix-power algorithm. -/
noncomputable def periodBirdMatrix {n r : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (A : Matrix (Fin r) (Fin r) (Fin n → ℚ)) :
    Matrix (PeriodMatrixAddress n r) (PeriodMatrixAddress n r) ℚ :=
  LinearMap.toMatrix' (periodBirdLinear T A)

noncomputable def periodBirdDetCoeff {n r : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (A : Matrix (Fin r) (Fin r) (Fin n → ℚ)) : Fin n → ℚ :=
  if h : 0 < r then
    (-1 : ℚ)^(r-1) • fun a =>
      ((periodBirdMatrix T A)^(r-1) *ᵥ fun q => A q.1.1 q.1.2 q.2) ((⟨0,h⟩,⟨0,h⟩), a)
  else fun _ => -1

private theorem periodBirdMatrix_pow {n r : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (A : Matrix (Fin r) (Fin r) (Fin n → ℚ)) (x : PeriodMatrixAddress n r → ℚ) (k : ℕ) :
    (periodBirdMatrix T A)^k *ᵥ x = (periodBirdLinear T A)^[k] x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← mulVec_mulVec, ih, Function.iterate_succ_apply', periodBirdMatrix,
      LinearMap.toMatrix'_mulVec]

private theorem decode_periodBirdStep_of_table {n r : ℕ}
    {F : Type} [Field F] [Algebra ℚ F] {θ : Basis (Fin n) ℚ F}
    {T : Fin n → Fin n → Fin n → ℚ} (hT : IsMultiplicationTable θ T)
    (B : Matrix (Fin r) (Fin r) (Fin n → ℚ)) (x : PeriodMatrixAddress n r → ℚ) :
    let read := θ.equivFun.symm
    (fun i j => read (fun a => periodBirdStep T B x ((i,j),a))) =
      stepEntry (B.map read) (fun i j => read (fun a => x ((i,j),a))) := by
  let read := θ.equivFun.symm
  dsimp only
  apply Matrix.ext
  intro i j
  have entry : (fun a => periodBirdStep T B x ((i,j),a)) =
    -(∑ k ∈ Finset.Ioi i, periodProduct T (B i j) (fun a => x ((k,k),a))) +
      ∑ k ∈ Finset.Ioi i, periodProduct T (B k j) (fun a => x ((i,k),a)) := by
    funext a
    simp only [periodBirdStep, Pi.add_apply, Pi.neg_apply, Finset.sum_apply]
  change read (fun a => periodBirdStep T B x ((i,j),a)) =
    stepEntry (B.map read) (fun i j => read (fun a => x ((i,j),a))) i j
  rw [entry]
  change _ = (-(∑ k ∈ Finset.Ioi i, read (fun a => x ((k,k),a)))) * read (B i j) +
    ∑ k ∈ Finset.Ioi i, read (fun a => x ((i,k),a)) * read (B k j)
  have mul (a b : Fin n → ℚ) : read (periodProduct T a b) = read a * read b :=
    decode_periodProduct_of_table hT a b
  simp only [map_add, map_neg, map_sum, mul]
  rw [neg_mul, Finset.sum_mul]
  congr 1
  · congr 1
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  · exact Finset.sum_congr rfl fun k _ => mul_comm _ _

/-- The determinant shares the positive-dimension computation and
uses the supplied field-unit vector in dimension zero. -/
noncomputable def periodBirdDetCoeffWithOne {n r : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (one : Fin n → ℚ) (B : Matrix (Fin r) (Fin r) (Fin n → ℚ)) : Fin n → ℚ :=
  if 0 < r then periodBirdDetCoeff T B else one

theorem decode_periodBirdDetCoeffWithOne {n r : ℕ} {F : Type} [Field F] [Algebra ℚ F]
    {θ : Basis (Fin n) ℚ F} {T : Fin n → Fin n → Fin n → ℚ} (hT : IsMultiplicationTable θ T)
    (one : Fin n → ℚ) (hOne : θ.equivFun.symm one = 1)
    (B : Matrix (Fin r) (Fin r) (Fin n → ℚ)) :
    θ.equivFun.symm (periodBirdDetCoeffWithOne T one B) = (B.map θ.equivFun.symm).det := by
  let read := θ.equivFun.symm
  let decode (x : PeriodMatrixAddress n r → ℚ) : Matrix (Fin r) (Fin r) F :=
    fun i j => read (fun a => x ((i,j),a))
  let v₀ (q : PeriodMatrixAddress n r) := B q.1.1 q.1.2 q.2
  have iterate (k : ℕ) : decode ((periodBirdLinear T B)^[k] v₀) = (stepEntry (B.map read))^[k] (B.map read) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [Function.iterate_succ_apply', ← ih]
      exact decode_periodBirdStep_of_table hT B _
  change read (periodBirdDetCoeffWithOne T one B) = (B.map read).det
  by_cases h : 0 < r
  · rw [periodBirdDetCoeffWithOne, ite_eq_left h, Matrix.det_eq_bird, periodBirdDetCoeff]
    simp only [dite_eq_left h]
    rw [map_smul]
    change (-1 : ℚ)^(r-1) • decode ((periodBirdMatrix T B)^(r-1) *ᵥ v₀) ⟨0,h⟩ ⟨0,h⟩ = _
    rw [periodBirdMatrix_pow, iterate]
    let A' : Matrix (Fin r) (Fin r) F := (stepEntry (B.map read))^[r-1] (B.map read)
    let x := A' ⟨0,h⟩ ⟨0,h⟩
    change ((-1 : ℚ)^(r-1)) • x = (-1 : F)^(r-1) * x
    calc
      _ = algebraMap ℚ F ((-1 : ℚ)^(r-1)) * x := Algebra.smul_def _ _
      _ = _ := by simp
  · rw [periodBirdDetCoeffWithOne, ite_eq_right h, hOne, Matrix.det_eq_bird, dite_eq_right h]

variable {p n r : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ F} {A : Fin n → Finset (ZMod p)}

/-- The uniform written determinant decodes to the intrinsic field-valued
determinant in every dimension. -/
theorem decode_periodBirdDetCoeff (hz : IsPrimitiveRoot ζ p)
    (pres : IsPeriodPresentation ζ F θ A) (size : ∀ i, (A i).card = finrank F K)
    (B : Matrix (Fin r) (Fin r) (Fin n → ℚ)) :
    let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
    θ.equivFun.symm (periodBirdDetCoeff T B) = (B.map θ.equivFun.symm).det := by
  intro T
  have same : periodBirdDetCoeffWithOne
      (periodMultiplicationTable p (fun i => (A i).image ZMod.val)) (fun _ => -1) B =
      periodBirdDetCoeff (periodMultiplicationTable p (fun i => (A i).image ZMod.val)) B := by
    unfold periodBirdDetCoeffWithOne
    split_ifs with h
    · rfl
    · rw [periodBirdDetCoeff, dite_eq_right h]
  change θ.equivFun.symm (periodBirdDetCoeff (periodMultiplicationTable p (fun i => (A i).image ZMod.val)) B) = _
  rw [← same]
  exact decode_periodBirdDetCoeffWithOne (periodMultiplicationTable_eq hz pres size) _
    (decode_periodOne hz pres) B

end PrimeFiltration.OneField
