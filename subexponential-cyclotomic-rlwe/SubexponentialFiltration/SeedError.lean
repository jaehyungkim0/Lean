import SubexponentialFiltration.ScalarRoundData

namespace SubexponentialFiltration

open QL Matrix NumberField
open scoped MatrixOrder

theorem scalarError_bound {F : Type} [Field F] [NumberField F] {g h u : F} {rho : ℚ}
    (v : Place F) (gp : 0 < v g) (hp : 0 < v h)
    (cap : AbsLe (scalarOffDiagonal fun _ : Fin 1 => u) ((rho : F) • scalarBlockMetric g h)) :
    |v u| ≤ (rho : ℝ)*√(v g*v h) := by
  have hm : (scalarOffDiagonal (fun _ : Fin 1 => u)).map v = !![0,v u;v u,0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [scalarOffDiagonal]
  have hg : (scalarBlockMetric g h).map v = !![v g,0;0,v h] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [scalarBlockMetric]
  exact abs_offDiagonal_le gp hp (by simpa only [hm,hg,QL.map_ratCast_smul] using cap.1 v)

private theorem frame_cancel (t : ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    (splitOrthogonalFrame (-t))ᵀ *
        ((splitOrthogonalFrame t)ᵀ*A*(splitOrthogonalFrame t)) *
        splitOrthogonalFrame (-t) = A := by
  have inv : splitOrthogonalFrame t * splitOrthogonalFrame (-t) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [splitOrthogonalFrame,Matrix.mul_apply,Fin.sum_univ_two]
  calc
    _ = (splitOrthogonalFrame t * splitOrthogonalFrame (-t))ᵀ * A *
      (splitOrthogonalFrame t * splitOrthogonalFrame (-t)) := by
        rw [transpose_mul]
        simp only [mul_assoc]
    _ = _ := by rw [inv,transpose_one,one_mul,mul_one]

/-- The order estimate in the integral split is exactly the order
estimate in the orthogonal split after the triangular correction. -/
theorem splitOrthogonal_le {g q w a b c sigma rho : ℝ}
    (gp : 0 < g) (hp : 0 < w-q^2/g)
    (aa : |a-sigma*g| ≤ rho*g)
    (bb : |b-splitCrossCenter (q/g) (sigma*g) (sigma*q) a| ≤ rho*√(g*(w-q^2/g)))
    (cc : |c-splitLastCenter (q/g) (sigma*g) (sigma*q) (sigma*w) a b| ≤ rho*(w-q^2/g)) :
    let G : Matrix (Fin 2) (Fin 2) ℝ := !![g,q;q,w]
    let H : Matrix (Fin 2) (Fin 2) ℝ := !![a,b;b,c]
    (sigma-2*rho) • G ≤ H ∧ H ≤ (sigma+2*rho) • G := by
  intro G H
  let t := q/g
  let C := splitOrthogonalFrame t
  let D : Matrix (Fin 2) (Fin 2) ℝ := !![g,0;0,w-q^2/g]
  have di : Cᵀ*G*C = D := splitBlock_diag gp.ne' q w
  have E : Cᵀ*(H-sigma • G)*C =
    !![a-sigma*g,b-splitCrossCenter t (sigma*g) (sigma*q) a;
      b-splitCrossCenter t (sigma*g) (sigma*q) a,c-splitLastCenter t
      (sigma*g) (sigma*q) (sigma*w) a b] := by
    have center : sigma • G = !![sigma*g,sigma*q;sigma*q,sigma*w] := by
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    rw [center]
    exact splitBlock_errors t (sigma*g) (sigma*q) (sigma*w) a b c
  have hi : Cᵀ*(H-sigma • G)*C ≤ (2*rho) • D := by
    rw [E]
    exact splitBlock_le gp hp aa bb cc
  have lo : -(Cᵀ*(H-sigma • G)*C) ≤ (2*rho) • D := by
    rw [E]
    have bound := splitBlock_le (a := -(a-sigma*g)) (b := -(b-splitCrossCenter t (sigma*g) (sigma*q) a))
      (c := -(c-splitLastCenter t (sigma*g) (sigma*q) (sigma*w) a b)) gp hp
      (by simpa only [abs_neg] using aa) (by simpa only [abs_neg] using bb)
      (by simpa only [abs_neg] using cc)
    convert bound using 1
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have upper : H-sigma • G ≤ (2*rho) • G := by
    rw [← di] at hi
    have restore := Matrix.conj_mono hi (splitOrthogonalFrame (-t))ᵀ
    simpa only [C,transpose_transpose,Matrix.smul_mul,Matrix.mul_smul,frame_cancel] using restore
  have lower : -(H-sigma • G) ≤ (2*rho) • G := by
    rw [← di] at lo
    have restore := Matrix.conj_mono lo (splitOrthogonalFrame (-t))ᵀ
    simpa only [C,transpose_transpose,neg_mul,mul_neg,Matrix.smul_mul,Matrix.mul_smul,frame_cancel] using restore
  rw [neg_sub] at lower
  refine ⟨?_,?_⟩
  · rw [sub_smul,sub_le_iff_le_add]
    simpa only [add_comm] using sub_le_iff_le_add.mp lower
  · simpa only [add_smul,add_comm] using sub_le_iff_le_add.mp upper

end SubexponentialFiltration
