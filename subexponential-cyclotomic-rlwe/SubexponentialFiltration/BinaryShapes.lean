import SubexponentialFiltration.BinaryWeights
import PrimeFiltration.SmoothTotientSquare

namespace SubexponentialFiltration

open QL QL.P01 Shape Square Matrix

private theorem binary_sum_column_lengths (a : ℕ) (f : ℕ → Shape 2) :
    ∑ k ∈ Finset.range a, f ((a • ω 2 1).colLen k) = a • f 1 := by
  rw [Finset.sum_congr rfl fun k hk =>
    by rw [colLen_smul_ω one_le_two, ite_eq_left (Finset.mem_range.1 hk)]]
  simp

private theorem binaryLamMinus (a : ℕ) : lamMinus 1 (a • ω 2 1) = 0 := by
  rw [lamMinus, cols_smul, cols_ω one_pos one_le_two, mul_one,
    binary_sum_column_lengths a fun c => ω 2 (1-c)]
  simp

private theorem binaryLamPlus (a : ℕ) : lamPlus 1 (a • ω 2 1) = a • ω 2 2 := by
  rw [lamPlus, cols_smul, cols_ω one_pos one_le_two, mul_one,
    binary_sum_column_lengths a fun c => ω 2 (1+c)]

/-- The actual component lattice for index `a` consists of the symmetric
power of degree `2*(m-a)` and the determinant power of degree `a`. -/
theorem binaryAscendShape {m : ℕ} (α : Alpha binaryInterior m) :
    α.nu = (2*(m-α.size)) • ω 2 1 + α.size • ω 2 2 := by
  have hshape := binaryShape_eq α
  unfold Alpha.nu nuOf
  rw [hshape, binaryLamMinus, binaryLamPlus, cols_smul, cols_ω one_pos one_le_two,
    mul_one, add_zero]

private theorem binaryShape_of_rows (a b : ℕ) (ν : Shape 2)
    (h₀ : ν 0 = b+a) (h₁ : ν 1 = a) : ν = b • ω 2 1 + a • ω 2 2 := by
  apply Shape.ext
  intro i
  fin_cases i
  · simpa [ω_apply] using h₀
  · simpa [ω_apply] using h₁

/-- Every path queried during binary descent uses an earlier row power of
even degree and an independently constructed determinant power. -/
theorem binaryDescendShape {l : ℕ} (path : Path (l • ω 2 1) (l • ω 2 1)) :
    let a := path.shape 1
    a ≤ l ∧ path.shape = (2*(l-a)) • ω 2 1 + a • ω 2 2 := by
  intro a
  have sz := path.shape_le.2
  simp only [psum, Finset.sum_filter, Fin.sum_univ_two] at sz
  have sum : path.shape 0 + a = 2*l := by
    simpa [a, ω_apply, two_mul] using sz
  have mono : a ≤ path.shape 0 := path.shape.antitone (by decide)
  refine ⟨by omega, binaryShape_of_rows a (2*(l-a)) path.shape (by omega) rfl⟩

end SubexponentialFiltration
