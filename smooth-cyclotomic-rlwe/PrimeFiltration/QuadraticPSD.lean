import PrimeFiltration.QuadraticElimination

/-! Totality of symmetric elimination over an absolutely quadratic real period field. -/
namespace PrimeFiltration.OneField

open QL QL.Descent Matrix Module Finset

private theorem schurPos {r : ℕ} {M : Matrix (Fin r) (Fin r) ℝ} (psd : M.PosSemidef)
    (i : Fin r) (nonzero : M i i ≠ 0) :
    (of (fun j k => M j k - (M i i)⁻¹ * (M i j * M i k))).PosSemidef := by
  let e : Fin r → ℝ := Pi.single i (1 : ℝ)
  let w : Fin r → ℝ := fun k => (M i i)⁻¹ * M i k
  let P := vecMulVec e w
  let D := M - M * P
  have sym (j : Fin r) : M j i = M i j := by simpa using psd.isHermitian.apply i j
  have entry (j k : Fin r) : D j k = M j k - (M i i)⁻¹ * (M i j * M i k) := by
    simp only [D, P, mul_vecMulVec, e, mulVec_single_one, Matrix.sub_apply, vecMulVec_apply, col_apply, w]
    rw [sym]; ring
  have atPivot (k : Fin r) : D i k = 0 := by rw [entry]; field_simp; ring
  have left : Pᴴ * D = 0 := by
    ext j k
    change (Pᴴ * D) j k = 0
    have hT : Pᴴ = vecMulVec w e := by ext a b; simp [P, vecMulVec_apply, mul_comm]
    rw [hT, vecMulVec_mul]
    simp [vecMulVec_apply, e, atPivot]
  have eq : (1-P)ᴴ * M * (1-P) = D := by
    rw [Matrix.mul_assoc, mul_sub, mul_one]
    change (1-P)ᴴ * D = D
    rw [conjTranspose_sub, conjTranspose_one, sub_mul, one_mul, left, sub_zero]
  have pos := psd.conjTranspose_mul_mul_same (1-P)
  rw [eq] at pos
  exact (show D = _ from Matrix.ext entry) ▸ pos

private theorem rowZero {r : ℕ} {M : Matrix (Fin r) (Fin r) ℝ} (psd : M.PosSemidef)
    (i : Fin r) (zero : M i i = 0) (j : Fin r) : M i j = 0 := by
  have dot : star (Pi.single i (1:ℝ)) ⬝ᵥ (M *ᵥ Pi.single i 1) = 0 := by simpa using zero
  have col := congrFun (psd.dotProduct_mulVec_zero_iff.mp dot) j
  simpa [← psd.isHermitian.apply i j] using col

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin 2) ℚ F} {A : Fin 2 → Finset (ZMod p)}

theorem decodeInverse (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ F θ A)
    (a : Coeff) (nonzero : a ≠ 0) : θ.equivFun.symm (inverseCoeff p a) = (θ.equivFun.symm a)⁻¹ := by
  have ne : θ.equivFun.symm a ≠ 0 := fun h => nonzero (θ.equivFun.symm.injective (h.trans θ.equivFun.symm.map_zero.symm))
  have det : (periodMulMatrix p a).det ≠ 0 := by
    rw [periodMulMatrix_correct hz pres, ← Algebra.norm_eq_matrix_det]
    exact Algebra.norm_ne_zero_iff.mpr ne
  have unit : θ.equivFun.symm (fun _ => (-1:ℚ)) = 1 := by
    obtain ⟨hs, _⟩ := quadraticPeriodRelations hz pres
    simp [Basis.equivFun_symm_apply, Fin.sum_univ_two, hs]
  have prod : mulCoeff p a (inverseCoeff p a) = fun _ => (-1:ℚ) := by
    unfold periodMulMatrix at det
    ext k
    fin_cases k <;>
      simp [mulCoeff, inverseCoeff, periodMulMatrix, Matrix.det_fin_two, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two] at det ⊢ <;> field_simp <;> grind
  rw [← mul_right_inj' ne, ← decodeProduct hz pres, prod, unit, mul_inv_cancel₀ ne]


private theorem schurEntry {r : ℕ} (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ F θ A)
    (B : WrittenForm r) (i : Fin r) (nz : B i i ≠ 0) (v : Place F) (j k : Fin r) :
    evaluate θ v (B - outerTerm p (inverseCoeff p (B i i)) (B i)) j k =
    evaluate θ v B j k - (evaluate θ v B i i)⁻¹ * (evaluate θ v B i j * evaluate θ v B i k) := by
  simp only [evaluate, outerTerm, Matrix.map_apply, Matrix.sub_apply, map_sub, map_mul, map_inv₀, decodeProduct hz pres, decodeInverse hz pres _ nz]

/-- Every matrix positive semidefinite at all real places completes the fixed-order
elimination, even when some leading principal minors vanish. -/
theorem diagonalFactors_total {r : ℕ} (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ F θ A)
    (realField : ∀ w : F →+* ℂ, ∃ v : F →+* ℝ, w = Complex.ofRealHom.comp v)
    (B : WrittenForm r) (psd : ∀ v : Place F, (evaluate θ v B).PosSemidef) :
    ∃ ds, diagonalFactors p B = some ds := by
  classical
  let emb : Fin 2 ≃ (F →ₐ[ℚ] ℂ) := (Fintype.equivFinOfCardEq (by
    rw [AlgHom.card, Module.finrank_eq_card_basis θ, Fintype.card_fin])).symm
  obtain ⟨v₀, _⟩ := realField (emb 0).toRingHom
  have inject (v : Place F) (c : Coeff) : v (θ.equivFun.symm c) = 0 ↔ c = 0 := by rw [map_eq_zero, ← θ.equivFun.symm.map_zero, θ.equivFun.symm.injective.eq_iff]
  have loop (is : List (Fin r)) (M : WrittenForm r) (pos : ∀ v, (evaluate θ v M).PosSemidef)
      (done : ∀ j, j ∉ is → evaluate θ v₀ M j j = 0) : ∃ ds, eliminate p M is = some ds := by
    induction is generalizing M with
    | nil =>
      have eq : M = 0 := by
        ext j k l
        have h := rowZero (pos v₀) j (done j (by simp)) k
        exact congrFun ((inject v₀ _).mp h) l
      exact ⟨[], by simp [eliminate, eq]⟩
    | cons i is ih =>
      by_cases zero : M i i = 0
      · obtain ⟨ds, eq⟩ := ih M pos (fun j hj => by
          by_cases eq : j = i
          · subst j; exact (inject v₀ _).mpr zero
          · exact done j (by simp [eq, hj]))
        exact ⟨ds, by simpa [eliminate, zero] using eq⟩
      · let a := inverseCoeff p (M i i)
        let N := M - outerTerm p a (M i)
        have positive (v : Place F) : 0 < evaluate θ v M i i :=
          (pos v).diag_nonneg.lt_of_ne (Ne.symm (fun e => zero ((inject v _).mp e)))
        have weight : positiveWeight p a = true := by
          apply decide_eq_true
          rw [periodMulMatrix_correct hz pres]
          apply quadraticPivot_positive θ _ realField
          intro v
          dsimp only [a]
          rw [decodeInverse hz pres _ zero, map_inv₀]
          exact inv_pos.mpr (positive v)
        have Npos (v : Place F) : (evaluate θ v N).PosSemidef := by
          have eq := Matrix.ext (schurEntry hz pres M i zero v)
          exact eq.symm ▸ schurPos (pos v) i (positive v).ne'
        have old (j : Fin r) (hj : j ∉ is) : evaluate θ v₀ N j j = 0 := by
          rw [schurEntry hz pres M i zero]
          by_cases h : j = i
          · subst j
            field_simp; ring
          · have vanished := done j (by simp [h, hj])
            have row := rowZero (pos v₀) j vanished i
            have sym : evaluate θ v₀ M i j = evaluate θ v₀ M j i := by
              simpa using (pos v₀).isHermitian.apply j i
            simp [vanished, sym, row]
        obtain ⟨ds, eq⟩ := ih N Npos old
        refine ⟨(a,M i)::ds, ?_⟩
        dsimp only [a, N] at weight eq ⊢
        simp [eliminate, zero, weight, eq]
  exact loop (List.finRange r) B psd (by simp)

end PrimeFiltration.OneField
