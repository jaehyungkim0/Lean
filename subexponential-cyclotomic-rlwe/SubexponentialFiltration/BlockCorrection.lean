import SubexponentialFiltration.PlaneRecode

namespace SubexponentialFiltration

open QL QL.P01 Matrix PrimeFiltration OneField Module

/-- Integral-coordinate centers for the second and third blocks, in
the order that leaves independent errors in orthogonal coordinates. -/
def splitCrossCenter {F : Type} [Ring F] (t h₀ h₁ a : F) : F := h₁+t*(a-h₀)

def splitLastCenter {F : Type} [Ring F] (t h₀ h₁ h₂ a b : F) : F :=
  h₂+2*t*(b-h₁)-t^2*(a-h₀)

def splitOrthogonalFrame {F : Type} [Ring F] (t : F) : Matrix (Fin 2) (Fin 2) F :=
  !![1,-t;0,1]

/-- The successive rank-one roundings introduce exactly their own three
errors in the orthogonal splitting. This identity is over the field,
so the written corrections can be performed by rational arithmetic. -/
theorem splitBlock_errors {F : Type} [CommRing F] (t h₀ h₁ h₂ a b c : F) :
    let C := splitOrthogonalFrame t
    Cᵀ * (!![a,b;b,c]-!![h₀,h₁;h₁,h₂]) * C =
      !![a-h₀, b-splitCrossCenter t h₀ h₁ a;
          b-splitCrossCenter t h₀ h₁ a, c-splitLastCenter t h₀ h₁ h₂ a b] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [splitOrthogonalFrame,splitCrossCenter,splitLastCenter,mul_apply,Fin.sum_univ_two] <;> ring

/-- Clearing the cross coefficient with the same frame gives the
original line metric and the quotient metric. -/
theorem splitBlock_diag {F : Type} [Field F] {h₀ : F} (nz : h₀ ≠ 0) (h₁ h₂ : F) :
    let C := splitOrthogonalFrame (h₁/h₀)
    Cᵀ * !![h₀,h₁;h₁,h₂] * C = !![h₀,0;0,h₂-h₁^2/h₀] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [splitOrthogonalFrame,mul_apply,Fin.sum_univ_two] <;>
      field_simp <;> ring

/-- Written coefficient programs realize the exact triangular centers. -/
def writtenSplitCross {n : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (t h₀ h₁ a : Fin n → ℚ) : Fin n → ℚ :=
  h₁+periodProduct T t (a-h₀)

def writtenSplitLast {n : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (t h₀ h₁ h₂ a b : Fin n → ℚ) : Fin n → ℚ :=
  h₂+(2 : ℚ) • periodProduct T t (b-h₁)-periodProduct T (periodProduct T t t) (a-h₀)

theorem writtenSplitCross_decode {n : ℕ} {F : Type} [Field F] [CharZero F] {θ : Basis (Fin n) ℚ F}
    {T : Fin n → Fin n → Fin n → ℚ} (hT : IsMultiplicationTable θ T)
    (t h₀ h₁ a : Fin n → ℚ) :
    θ.equivFun.symm (writtenSplitCross T t h₀ h₁ a) =
      splitCrossCenter (θ.equivFun.symm t) (θ.equivFun.symm h₀) (θ.equivFun.symm h₁) (θ.equivFun.symm a) := by
  simp only [writtenSplitCross, splitCrossCenter,map_add,map_sub,decode_periodProduct_of_table hT]

theorem writtenSplitLast_decode {n : ℕ} {F : Type} [Field F] [CharZero F] {θ : Basis (Fin n) ℚ F}
    {T : Fin n → Fin n → Fin n → ℚ} (hT : IsMultiplicationTable θ T)
    (t h₀ h₁ h₂ a b : Fin n → ℚ) :
    θ.equivFun.symm (writtenSplitLast T t h₀ h₁ h₂ a b) =
      splitLastCenter (θ.equivFun.symm t) (θ.equivFun.symm h₀) (θ.equivFun.symm h₁)
        (θ.equivFun.symm h₂) (θ.equivFun.symm a) (θ.equivFun.symm b) := by
  simp only [writtenSplitLast,splitLastCenter,map_add,map_sub,map_smul,decode_periodProduct_of_table hT,
    Rat.smul_def,Rat.cast_ofNat]
  ring

end SubexponentialFiltration
