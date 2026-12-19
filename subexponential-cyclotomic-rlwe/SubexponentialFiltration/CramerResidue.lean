import SubexponentialFiltration.PivotReconstruction
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

namespace SubexponentialFiltration

open Matrix

/-- A normalized row of the original rational space is a row of its
Cramer numerators divided by the pivot determinant. -/
def pivotNumerators {u d : ℕ} (A : Matrix (Fin u) (Fin d) ℤ)
    (piv : Fin u → Fin d) : Matrix (Fin u) (Fin d) ℤ :=
  (A.submatrix id piv).adjugate * A

theorem pivotNumerators_eq_cramer {u d : ℕ} (A : Matrix (Fin u) (Fin d) ℤ)
    (piv : Fin u → Fin d) (i : Fin u) (j : Fin d) :
    pivotNumerators A piv i j = ((A.submatrix id piv).updateCol i (A.col j)).det := by
  rw [← cramer_apply,cramer_eq_adjugate_mulVec]
  rfl

/-- If integer lift rows have the identity pivot block and agree modulo
q with integer combinations of the original rows, their entries are the
residues of the corresponding Cramer fractions. -/
theorem cramerResidues {u d q : ℕ} [NeZero q] (A z : Matrix (Fin u) (Fin d) ℤ)
    (piv : Fin u → Fin d) (c : Matrix (Fin u) (Fin u) ℤ)
    (lift : z.map (Int.castRingHom (ZMod q)) = (c*A).map (Int.castRingHom (ZMod q)))
    (normal : z.submatrix id piv = 1) :
    ∀ i j, (z i j : ZMod q) * ((A.submatrix id piv).det : ZMod q) =
      (pivotNumerators A piv i j : ZMod q) := by
  let f := Int.castRingHom (ZMod q)
  let Q := (A.submatrix id piv).map f
  let U := c.map f
  let V := A.map f
  have l : z.map f = U*V := lift.trans (Matrix.map_mul (f := f))
  have uQ : U*Q = 1 := by
    have h := congrArg (fun R : Matrix (Fin u) (Fin d) (ZMod q) => R.submatrix id piv) l
    change (z.submatrix id piv).map f = U*Q at h
    rw [normal,Matrix.map_one f (map_zero f) (map_one f)] at h
    exact h.symm
  have e : Q.adjugate = Q.det • U := by
    calc
      _ = (U*Q)*Q.adjugate := by rw [uQ,one_mul]
      _ = _ := by rw [Matrix.mul_assoc,mul_adjugate,Matrix.mul_smul,mul_one]
  intro i j
  have read : (pivotNumerators A piv).map f = Q.adjugate*V := by
    unfold pivotNumerators
    rw [show ((A.submatrix id piv).adjugate*A).map f =
      (A.submatrix id piv).adjugate.map f * A.map f from Matrix.map_mul (f := f)]
    exact congrArg (fun Z : Matrix (Fin u) (Fin u) (ZMod q) => Z * V)
      (RingHom.map_adjugate f (A.submatrix id piv))
  change ((z.map f) i j)*f (A.submatrix id piv).det = ((pivotNumerators A piv).map f) i j
  rw [l,read,RingHom.map_det]
  change (U*V) i j * Q.det = (Q.adjugate*V) i j
  rw [e,Matrix.smul_mul,Matrix.smul_apply,smul_eq_mul,mul_comm]

/-- Correct normalized rational output from bounded minors and exact
modular pivot lifts. -/
theorem reconstructPivotRows_cramer {u d q H : ℕ} [NeZero q] (qbig : 1 < q)
    (A z : Matrix (Fin u) (Fin d) ℤ) (piv : Fin u → Fin d)
    (c : Matrix (Fin u) (Fin u) ℤ)
    (lift : z.map (Int.castRingHom (ZMod q)) = (c*A).map (Int.castRingHom (ZMod q)))
    (normal : z.submatrix id piv = 1)
    (unit : IsUnit ((A.submatrix id piv).det : ZMod q))
    (hdet : |(A.submatrix id piv).det| ≤ (H : ℤ))
    (hminors : ∀ i j, |((A.submatrix id piv).updateCol i (A.col j)).det| ≤ (H : ℤ))
    (large : 2*H^2 < q) :
    reconstructPivotRows q H z =
      some ((((A.submatrix id piv).det : ℚ)⁻¹) • ((pivotNumerators A piv).map (Int.castRingHom ℚ))) := by
  apply reconstructPivotRows_eq large
  intro i j
  have r := ratio_fitsResidue qbig unit ((pivotNumerators_eq_cramer A piv i j).symm ▸ hminors i j)
    hdet (cramerResidues A z piv c lift normal i j)
  simpa only [Matrix.smul_apply,Matrix.map_apply,Int.coe_castRingHom,smul_eq_mul,div_eq_mul_inv,mul_comm] using r

end SubexponentialFiltration
