import SubexponentialFiltration.BinaryPass

namespace SubexponentialFiltration

open QL QL.P01 Shape PrimeFiltration OneField Module NumberField

/-- The two initial entries of the ascending recurrence. The form on
degree two is the square of the supplied degree-one majorant. -/
noncomputable def binaryInitialRows {n : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (one : Fin n → ℚ) (L : StoredRow n 1) : BinaryRows n :=
  [⟨2,tableWeylMajorantProduct T one (2 • ω 2 1) [⟨1 • ω 2 1,L⟩,⟨1 • ω 2 1,L⟩]⟩,
   ⟨0,tableWeylMajorantProduct T one (0 • ω 2 1) []⟩]

theorem binaryInitialRows_spec {n : ℕ} {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    {θ : Basis (Fin n) ℚ F} {T : Fin n → Fin n → Fin n → ℚ}
    (hT : IsMultiplicationTable θ T) (one : Fin n → ℚ) (hOne : θ.equivFun.symm one = 1)
    (U : LatData F (Fin 2)) (L : StoredRow n 1)
    (good : (U.weylN (1 • ω 2 1)).IsMajorized (decodeWeylMajorant θ ⟨_,L⟩).2) :
    let row := binaryRowRead (binaryInitialRows T one L)
    (U.weylN (0 • ω 2 1)).IsMajorized (decodeWeylMajorant θ ⟨_,row 0⟩).2 ∧
    (row 0).2.2 = 1 ∧
    (U.weylN (2 • ω 2 1)).IsMajorized (decodeWeylMajorant θ ⟨_,row 2⟩).2 ∧
    (row 2).2.2 = L.2.2^2 := by
  intro row
  have zero : row 0 = tableWeylMajorantProduct T one (0 • ω 2 1) [] := by
    change binaryRowRead (binaryInitialRows T one L) 0 = _
    unfold binaryInitialRows
    rw [binaryRowRead_other _ _ (by decide : (2 : ℕ) ≠ 0), binaryRowRead_here]
  have two : row 2 = tableWeylMajorantProduct T one (2 • ω 2 1)
      [⟨1 • ω 2 1,L⟩,⟨1 • ω 2 1,L⟩] := by
    change binaryRowRead (binaryInitialRows T one L) 2 = _
    unfold binaryInitialRows
    rw [binaryRowRead_here]
  have z := tableWeylMajorantProduct_spec hT one hOne U (0 • ω 2 1) [] (by simp)
    (by simp : ∀ a ∈ ([] : List (WrittenWeylMajorant n 2)), _)
  have t := tableWeylMajorantProduct_spec hT one hOne U (2 • ω 2 1)
    [⟨1 • ω 2 1,L⟩,⟨1 • ω 2 1,L⟩]
    (by simp [two_smul]) (by
      intro a h
      have eq : a = ⟨1 • ω 2 1,L⟩ := by simpa using h
      exact eq.symm ▸ good)
  rw [zero,two]
  exact ⟨z.1,rfl,t.1,by simp [tableWeylMajorantProduct,pow_two]⟩

end SubexponentialFiltration
