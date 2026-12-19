import PrimeFiltration.PeriodRectangularUniform
import QL.P01.Data.Flag

namespace PrimeFiltration.OneField
open QL QL.Shape Matrix Module NumberField

/-- The leading minor padded with an identity block. The caller supplies
the scalar representing the written multiplicative identity. -/
def paddedLeadingMinor {R : Type} [Zero R] {d : ℕ} (one : R) (g : ℕ)
    (B : Matrix (Fin d) (Fin d) R) : Matrix (Fin d) (Fin d) R :=
  fun i j => if i.val < g ∧ j.val < g then B i j else if i = j then one else 0

theorem paddedLeadingMinor_det {R : Type} [CommRing R] {d g : ℕ}
    (hg : g ≤ d) (B : Matrix (Fin d) (Fin d) R) :
    (paddedLeadingMinor 1 g B).det = (B.submatrix (Fin.castLE hg) (Fin.castLE hg)).det := by
  let e : Fin g ⊕ Fin (d-g) ≃ Fin d := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hg))
  have eqA (i : Fin g) : e (.inl i) = i.castLE hg := Fin.ext rfl
  have valA (i : Fin g) : (e (.inl i)).val < g := i.isLt
  have valD (i : Fin (d-g)) : ¬(e (.inr i)).val < g := by
    change ¬g + i.val < g
    omega
  have eq : (paddedLeadingMinor 1 g B).submatrix e e =
      fromBlocks (B.submatrix (Fin.castLE hg) (Fin.castLE hg))
        0 0 (1 : Matrix (Fin (d-g)) (Fin (d-g)) R) := by
    apply Matrix.ext
    intro i j
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        change paddedLeadingMinor 1 g B (e (.inl i)) (e (.inl j)) = B (i.castLE hg) (j.castLE hg)
        rw [paddedLeadingMinor, ite_eq_left ⟨valA i,valA j⟩, eqA, eqA]
      | inr j =>
        change paddedLeadingMinor 1 g B (e (.inl i)) (e (.inr j)) = 0
        simp only [paddedLeadingMinor, valD j, and_false, ite_false, e.apply_eq_iff_eq, Sum.inl_ne_inr]
    | inr i =>
      cases j with
      | inl j =>
        change paddedLeadingMinor 1 g B (e (.inr i)) (e (.inl j)) = 0
        simp only [paddedLeadingMinor, valD i, false_and, ite_false, e.apply_eq_iff_eq, Sum.inr_ne_inl]
      | inr j =>
        change paddedLeadingMinor 1 g B (e (.inr i)) (e (.inr j)) = (1 : Matrix (Fin (d-g)) (Fin (d-g)) R) i j
        simp only [paddedLeadingMinor, valD i, false_and, ite_false, e.apply_eq_iff_eq, Sum.inr.injEq,
          Matrix.one_apply]
  rw [← det_submatrix_equiv_self e (paddedLeadingMinor 1 g B), eq, det_fromBlocks_zero₂₁, det_one, mul_one]

/-- One block for each column in a shape. Its determinant equals the
product of the associated leading minors. -/
def flagBlockMatrix {R : Type} [Zero R] {d : ℕ} (one : R) (ν : Shape d)
    (B : Matrix (Fin d) (Fin d) R) : Matrix (Fin (d*ν.cols)) (Fin (d*ν.cols)) R :=
  (blockDiagonal (fun c : Fin ν.cols => paddedLeadingMinor one (ν.len c) B)).submatrix
    finProdFinEquiv.symm finProdFinEquiv.symm

theorem flagBlockMatrix_det {R : Type} [CommRing R] {d : ℕ} (ν : Shape d)
    (B : Matrix (Fin d) (Fin d) R) :
    (flagBlockMatrix 1 ν B).det =
      ∏ c : Fin ν.cols, (B.submatrix (Fin.castLE (ν.len_le c)) (Fin.castLE (ν.len_le c))).det := by
  rw [flagBlockMatrix, det_submatrix_equiv_self, det_blockDiagonal]
  exact Finset.prod_congr rfl fun c _ => paddedLeadingMinor_det (ν.len_le c) B

theorem flagBlockMatrix_decode_of_one {n d : ℕ} {F : Type} [Field F] [Algebra ℚ F]
    {θ : Basis (Fin n) ℚ F} {one : Fin n → ℚ} (hOne : θ.equivFun.symm one = 1)
    (ν : Shape d) (B : Matrix (Fin d) (Fin d) (Fin n → ℚ)) :
    (flagBlockMatrix one ν B).map θ.equivFun.symm =
      flagBlockMatrix 1 ν (B.map θ.equivFun.symm) := by
  apply Matrix.ext
  intro i j
  simp only [flagBlockMatrix, Matrix.map_apply, Matrix.submatrix_apply, blockDiagonal_apply]
  split_ifs
  · simp only [paddedLeadingMinor]
    split_ifs <;> first | rfl | exact hOne | exact map_zero _
  · exact map_zero _

variable {p n d : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ F} {A : Fin n → Finset (ZMod p)}

theorem flagBlockMatrix_decode (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ F θ A)
    (ν : Shape d) (B : Matrix (Fin d) (Fin d) (Fin n → ℚ)) :
    (flagBlockMatrix (fun _ => -1) ν B).map θ.equivFun.symm =
      flagBlockMatrix 1 ν (B.map θ.equivFun.symm) := by
  exact flagBlockMatrix_decode_of_one (decode_periodOne hz pres) ν B

end PrimeFiltration.OneField
