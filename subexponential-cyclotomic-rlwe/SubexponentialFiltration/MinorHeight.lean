import QL.LinAlg.Form.Schwarz
import QL.LinAlg.Positive.SimDiag
import QL.Lattice.Hermitian.Degree.Covolume

namespace SubexponentialFiltration

open QL Matrix Module NumberField
open scoped MatrixOrder

/-- Each maximal minor is bounded by the Gram determinant of the
selected columns in the input metric and the diagonal of its inverse.
This includes repeated row indices, which have zero determinant. -/
theorem minor_sq_le_gram {d u : ℕ} {G : Matrix (Fin d) (Fin d) ℝ}
    (hG : G.PosDef) (A : Matrix (Fin d) (Fin u) ℝ) (row : Fin u → Fin d)
    {C : ℝ} (C0 : 0 ≤ C) (upper : ∀ i, G⁻¹ i i ≤ C) :
    (A.submatrix row id).det ^ 2 ≤ ((u : ℝ)*C)^u * (Aᵀ*G*A).det := by
  let D := A.submatrix row id
  let H := Aᵀ*G*A
  have g : H.PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hG.posSemidef.conjTranspose_mul_mul_same A
  have dot (x : Fin u → ℝ) :
      quad (Dᵀ*D) x ≤ ((u : ℝ)*C)*quad H x := by
    have v (i : Fin u) : (D *ᵥ x) i = (A *ᵥ x) (row i) := rfl
    rw [quad_transpose_mul]
    have eq : quad H x = quad G (A *ᵥ x) := by
      exact quad_conj A G x
    rw [eq,dotProduct]
    calc
      _ = ∑ i : Fin u, ((A *ᵥ x) (row i)) ^ 2 := by simp only [v,sq]
      _ ≤ ∑ _ : Fin u, C*quad G (A *ᵥ x) := Finset.sum_le_sum fun i _ =>
        (coord_sq_le hG (A *ᵥ x) (row i)).trans
          (mul_le_mul_of_nonneg_right (upper _) (hG.quad_nonneg _))
      _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]; ring
  have pres : (Dᵀ*D).PosSemidef := posSemidef_transpose_mul D
  have rg : (((u : ℝ)*C) • H).PosSemidef := g.smul (mul_nonneg (Nat.cast_nonneg _) C0)
  have ord : Dᵀ*D ≤ ((u : ℝ)*C) • H := by
    apply Matrix.le_iff.mpr
    apply PosSemidef.of_dotProduct_mulVec_nonneg (rg.1.sub pres.1)
    intro x
    rw [star_trivial,sub_mulVec,dotProduct_sub,sub_nonneg,← quad_apply,← quad_apply]
    change quad (Dᵀ*D) x ≤ quad (((u : ℝ)*C) • H) x
    conv_rhs => rw [quad_apply,smul_mulVec,dotProduct_smul,← quad_apply]
    exact dot x
  have dt := pres.det_mono ord
  rw [det_mul,det_transpose,← sq,det_smul,Fintype.card_fin] at dt
  exact dt

/-- Positive degree makes the covolume of a line at most the base
integer covolume. -/
theorem positiveLine_covol_le {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    {M : HermitianLattice F (Fin 2)} (W : M.Saturated) (rank : moduleRank W.1 = 1)
    (pos : 0 ≤ M.metric.degree W.1) : M.metric.covol W.1 ≤ intCovol F := by
  rw [M.metric.covol_eq (M.fg_of_le W.2.le), rank, pow_one]
  apply mul_le_of_le_one_right intCovol_pos.le
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg _) pos))

end SubexponentialFiltration
