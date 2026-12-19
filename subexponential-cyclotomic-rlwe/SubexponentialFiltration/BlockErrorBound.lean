import SubexponentialFiltration.BlockCorrection
import QL.LinAlg.Positive.Order

namespace SubexponentialFiltration

open Matrix
open scoped MatrixOrder

/-- Cauchy--Schwarz in a diagonal binary metric. -/
theorem scalarCross_cauchy {g h : ℝ} (hg : 0 < g) (hh : 0 < h) (x y : ℝ) :
    2*√(g*h)*|x*y| ≤ g*x^2+h*y^2 := by
  have q := sq_nonneg (√g*|x|-√h*|y|)
  have eqg : (√g * |x|)^2 = g*x^2 := by rw [mul_pow,Real.sq_sqrt hg.le,sq_abs]
  have eqh : (√h * |y|)^2 = h*y^2 := by rw [mul_pow,Real.sq_sqrt hh.le,sq_abs]
  rw [Real.sqrt_mul hg.le,abs_mul]
  nlinarith only [q,eqg,eqh]

theorem offDiagonal_le {g h u rho : ℝ} (hg : 0 < g) (hh : 0 < h)
    (cap : |u| ≤ rho*√(g*h)) :
    (!![0,u;u,0] : Matrix (Fin 2) (Fin 2) ℝ) ≤ rho • !![g,0;0,h] := by
  rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · apply Matrix.IsHermitian.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp
  · intro w
    have rho0 : 0 ≤ rho := nonneg_of_mul_nonneg_left ((abs_nonneg u).trans cap)
      (Real.sqrt_pos.mpr (mul_pos hg hh))
    have hand := mul_le_mul_of_nonneg_left (scalarCross_cauchy hg hh (w 0) (w 1)) rho0
    have limit := mul_le_mul_of_nonneg_right cap (show 0 ≤ 2*|w 0*w 1| by positivity)
    have sign : u*(w 0*w 1) ≤ |u| * |w 0*w 1| := by
      rw [← abs_mul]
      exact le_abs_self _
    simp [dotProduct,mulVec,Fin.sum_univ_two]
    nlinarith only [hand,limit,sign]

/-- The two normalized sum and difference vectors recover the scalar
cross-error bound from the operator bound. -/
theorem abs_offDiagonal_le {g h u rho : ℝ} (hg : 0 < g) (hh : 0 < h)
    (cap : (!![0,u;u,0] : Matrix (Fin 2) (Fin 2) ℝ) ≤ rho • !![g,0;0,h]) :
    |u| ≤ rho*√(g*h) := by
  rw [Matrix.le_iff,Matrix.posSemidef_iff_dotProduct_mulVec] at cap
  have a := cap.2 (![√h,√g] : Fin 2 → ℝ)
  have b := cap.2 (![√h,-√g] : Fin 2 → ℝ)
  simp [dotProduct,mulVec,Fin.sum_univ_two] at a b
  rw [Real.sqrt_mul hg.le]
  have sqg := Real.sq_sqrt hg.le
  have sqh := Real.sq_sqrt hh.le
  have pos : 0 < √g*√h := mul_pos (Real.sqrt_pos.mpr hg) (Real.sqrt_pos.mpr hh)
  have fac : rho*g*h = (rho*(√g*√h))*(√g*√h) := by
    calc
      rho*g*h = rho*(√g)^2*(√h)^2 := by rw [sqg,sqh]
      _ = _ := by ring
  apply abs_le.mpr
  constructor
  · by_contra! lt
    have he := mul_lt_mul_of_pos_right lt pos
    nlinarith only [he,b,sqg,sqh,fac,
      congrArg (fun y : ℝ => rho*g*y) sqh,congrArg (fun y : ℝ => rho*h*y) sqg]
  · by_contra! lt
    have he := mul_lt_mul_of_pos_right lt pos
    nlinarith only [he,a,sqg,sqh,fac,
      congrArg (fun y : ℝ => rho*g*y) sqh,congrArg (fun y : ℝ => rho*h*y) sqg]

/-- The combined three block errors cost at most twice the scalar
tolerance in the orthogonal splitting. -/
theorem splitBlock_le {g h a b c rho : ℝ} (hg : 0 < g) (hh : 0 < h)
    (aa : |a| ≤ rho*g) (bb : |b| ≤ rho*√(g*h)) (cc : |c| ≤ rho*h) :
    (!![a,b;b,c] : Matrix (Fin 2) (Fin 2) ℝ) ≤ (2*rho) • !![g,0;0,h] := by
  let D : Matrix (Fin 2) (Fin 2) ℝ := !![g,0;0,h]
  have diagonals : (!![a,0;0,c] : Matrix (Fin 2) (Fin 2) ℝ) ≤ rho • D := by
    rw [Matrix.le_iff,Matrix.posSemidef_iff_dotProduct_mulVec]
    constructor
    · apply Matrix.IsHermitian.ext
      intro i j
      fin_cases i <;> fin_cases j <;> simp [D]
    · intro w
      have la : 0 ≤ (rho*g-a)*(w 0)^2 := mul_nonneg (sub_nonneg.mpr ((le_abs_self a).trans aa)) (sq_nonneg _)
      have lc : 0 ≤ (rho*h-c)*(w 1)^2 := mul_nonneg (sub_nonneg.mpr ((le_abs_self c).trans cc)) (sq_nonneg _)
      simp [D,dotProduct,mulVec,Fin.sum_univ_two]
      nlinarith only [la,lc]
  have off := offDiagonal_le hg hh bb
  have total := add_le_add diagonals off
  have source : (!![a,0;0,c] : Matrix (Fin 2) (Fin 2) ℝ)+!![0,b;b,0] = !![a,b;b,c] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rwa [source,← add_smul,← two_mul] at total

end SubexponentialFiltration
