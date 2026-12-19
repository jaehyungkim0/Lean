import SubexponentialFiltration.ContinuedFractionFuel
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate

namespace SubexponentialFiltration

open Matrix

/-- The unit denominator of a Cramer ratio allows cancellation
before testing a residue in lowest terms. -/
theorem ratio_fitsResidue {q : ℕ} [NeZero q] {z a b H : ℤ}
    (qbig : 1 < q) (bunit : IsUnit (b : ZMod q)) (hn : |a| ≤ H) (hd : |b| ≤ H)
    (reduce : (z : ZMod q)*(b : ZMod q) = a) :
    FitsResidue z q H ((a : ℚ)/b) := by
  let r : ℚ := (a : ℚ)/b
  have nz : b ≠ 0 := by
    intro e
    rw [e,Int.cast_zero] at bunit
    let fact : Fact (1 < q) := ⟨qbig⟩
    exact not_isUnit_zero bunit
  have eq : r = Rat.divInt a b := (Rat.divInt_eq_div a b).symm
  obtain ⟨v,va,vb⟩ := Rat.num_den_mk nz eq
  have vu : IsUnit (v : ZMod q) := by
    rw [vb,Int.cast_mul] at bunit
    exact isUnit_of_mul_isUnit_left bunit
  have v0 : v ≠ 0 := fun eq => nz (by simp [vb,eq])
  have v1 : 1 ≤ |v| := Int.one_le_abs v0
  have rden : (0 : ℤ) < r.den := by exact_mod_cast r.pos
  change FitsResidue z q H r
  refine ⟨?_,?_,?_⟩
  · apply le_trans _ hn
    rw [va,abs_mul]
    exact le_mul_of_one_le_left (abs_nonneg _) v1
  · apply le_trans _ hd
    rw [vb,abs_mul,abs_of_pos rden]
    exact le_mul_of_one_le_left rden.le v1
  · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    rw [Int.cast_sub,Int.cast_mul,sub_eq_zero]
    have rel := reduce
    rw [vb,va,Int.cast_mul,Int.cast_mul] at rel
    rw [mul_left_comm] at rel
    exact vu.mul_left_cancel rel

/-- Reconstruct all entries of the normalized basis from its residues
using the verified logarithmic continued-fraction bound. -/
def reconstructPivotRows {u d : ℕ} (q H : ℕ) (z : Matrix (Fin u) (Fin d) ℤ) :
    Option (Matrix (Fin u) (Fin d) ℚ) :=
  let w i j := recoverResidue (2*(q.log2+1)+1) (z i j) q H
  if (List.finRange u).all (fun i => (List.finRange d).all (fun j => (w i j).isSome)) then
    some (Matrix.of fun i j => (w i j).getD 0)
  else none

theorem reconstructPivotRows_eq {u d q H : ℕ} {z : Matrix (Fin u) (Fin d) ℤ}
    {A : Matrix (Fin u) (Fin d) ℚ} (big : 2*H^2 < q)
    (fit : ∀ i j, FitsResidue (z i j) q H (A i j)) :
    reconstructPivotRows q H z = some A := by
  have vals (i : Fin u) (j : Fin d) :
      recoverResidue (2*(q.log2+1)+1) (z i j) q H = some (A i j) := by
    have h := recoverResidue_log_complete (z := z i j) (m := q) (H := H)
      (by exact_mod_cast big) (fit i j)
    simpa only [Int.toNat_natCast] using h
  have all : (List.finRange u).all (fun i => (List.finRange d).all (fun j =>
      (recoverResidue (2*(q.log2+1)+1) (z i j) q H).isSome)) = true := by
    simp [List.all_eq_true,vals]
  unfold reconstructPivotRows
  rw [ite_eq_left all]
  apply congrArg some
  ext i j
  simp only [Matrix.of_apply,vals,Option.getD_some]

end SubexponentialFiltration
