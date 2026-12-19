import SubexponentialFiltration.BlockErrorBound
import PrimeFiltration.SmoothTotientRoundingTrial

namespace SubexponentialFiltration

open QL QL.P01 PrimeFiltration OneField RankOne Matrix Module NumberField
open scoped MatrixOrder

/-- Embed a scalar functional in the symmetric off-diagonal block of
a two-by-two form. Repeating a metric on both axes covers diagonal
entries using the same rounding program. -/
def scalarOffDiagonal {F : Type} [Field F] : (Fin 1 → F) →ₗ[F] Matrix (Fin 2) (Fin 2) F where
  toFun u := !![0,u 0;u 0,0]
  map_add' u v := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_smul' c u := by ext i j; fin_cases i <;> fin_cases j <;> simp

def scalarBlockMetric {F : Type} [Field F] (g h : F) : Matrix (Fin 2) (Fin 2) F :=
  !![g,0;0,h]

theorem scalarBlockMetric_pos {F : Type} [Field F] {g h : F}
    (gp : ∀ v : Place F, 0 < v g) (hp : ∀ v : Place F, 0 < v h) :
    TotPos (scalarBlockMetric g h) := by
  intro v
  have e : (scalarBlockMetric g h).map v = diagonal ![v g, v h] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [scalarBlockMetric]
  rw [e, Matrix.posDef_diagonal_iff]
  intro i
  fin_cases i
  · exact gp v
  · exact hp v

set_option maxHeartbeats 1200000 in
/-- The line with metric coefficient (g*h) has the precise norming point
needed to round the cross block against diagonal metrics (g,h). -/
theorem scalarRoundingData {F : Type} [Field F] [NumberField F] [SphereFacts]
    (U : LatData F (Fin 1)) {g h : F} (product : U.T = formMatrix (g*h))
    (gp : ∀ v : Place F, 0 < v g) (hp : ∀ v : Place F, 0 < v h) :
    (NLat.sphere U).RoundingData scalarOffDiagonal (scalarBlockMetric g h) 1 1 := by
  classical
  refine ⟨?_,?_,scalarBlockMetric_pos gp hp,one_pos,le_rfl,?_⟩
  · intro x y he
    funext i
    fin_cases i
    exact congrFun₂ he 0 1
  · intro u
    ext i j
    fin_cases i <;> fin_cases j <;> simp [scalarOffDiagonal]
  · intro v
    let a := √(v g*v h)
    let z : Fin 1 → ℝ := fun _ => 1/a
    let c : Fin 1 → ℂ := fun i => z i
    have apos : 0 < a := Real.sqrt_pos.2 (mul_pos (gp v) (hp v))
    have sq : a^2 = v g*v h := Real.sq_sqrt (mul_nonneg (gp v).le (hp v).le)
    refine ⟨{c},?_,by simp,?_⟩
    · intro w hw
      have e : w = c := by simpa using hw
      subst w
      refine ⟨z,?_,rfl⟩
      rw [product]
      simp only [formMatrix,dotProduct,mulVec,Fin.sum_univ_one, Matrix.map_apply,map_mul,z]
      rw [← sq]
      change (1/a)*(a^2*(1/a)) = 1
      field_simp [apos.ne']
    · intro u
      have ev : liftAt (E := F) scalarOffDiagonal v u = !![0,u 0;u 0,0] := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [liftAt,scalarOffDiagonal]
      have norm : supFun (↑({c} : Finset (Fin 1 → ℂ))) u = |u 0|/a := by
        have f : (⨆ (_ : (↑({c} : Finset (Fin 1 → ℂ)) : Set (Fin 1 → ℂ))), |u 0|/a) = |u 0|/a := by
          have : Nonempty (↑({c} : Finset (Fin 1 → ℂ)) : Set (Fin 1 → ℂ)) := ⟨⟨c,by simp⟩⟩
          simp
        rw [supFun,← f]
        congr 1
        funext r
        have e : (r : Fin 1 → ℂ) = c := by simpa using r.2
        rw [e]
        simp [complexValue,castVec,dotProduct,c,z,abs_of_pos apos,div_eq_mul_inv]
      have cap : |u 0| ≤ (|u 0|/a)*√(v g*v h) := by
        change |u 0| ≤ |u 0|/a*a
        rw [div_mul_cancel₀ _ apos.ne']
      have G : (scalarBlockMetric g h).map v = !![v g,0;0,v h] := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [scalarBlockMetric]
      rw [ev,norm,one_mul,G]
      refine ⟨offDiagonal_le (gp v) (hp v) cap,?_⟩
      have en : -(!![0,u 0;u 0,0] : Matrix (Fin 2) (Fin 2) ℝ) = !![0,-u 0;-u 0,0] := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp
      rw [en]
      exact offDiagonal_le (gp v) (hp v) (by rwa [abs_neg])

end SubexponentialFiltration
