import PrimeFiltration.PrimePowerWrittenPlane
import PrimeFiltration.PeriodRelativePlaneInput

namespace PrimeFiltration

open QL QL.P01 Matrix Module NumberField OneField PrimeFiltration.RankOne

variable {n m : ℕ} {K : Type} [Field K] [NumberField K]
    {F L : IntermediateField ℚ K} {α : Basis (Fin n) ℚ F} {β : Basis (Fin m) ℚ L}
    {h : F ≤ L} {T : Fin m → Fin m → Fin m → ℚ} {U : Fin n → Fin n → Fin n → ℚ}
    {E : Matrix (Fin m) (Fin n) ℚ}

/-- Decode the written inclusion through its verified matrix entries. -/
theorem primePowerInclusion_mulVec
    (hE : ∀ i j, E i j = β.repr (IntermediateField.inclusion h (α j)) i)
    (x : Fin n → ℚ) :
    β.equivFun.symm (E *ᵥ x) = IntermediateField.inclusion h (α.equivFun.symm x) := by
  apply β.equivFun.injective
  rw [LinearEquiv.apply_symm_apply]
  have res : IntermediateField.inclusion h (α.equivFun.symm x) =
      ∑ j, x j • IntermediateField.inclusion h (α j) := by
    rw [Basis.equivFun_symm_apply, map_sum]
    apply Finset.sum_congr rfl
    intro j _
    exact map_smul (IntermediateField.inclusion h).toLinearMap _ _
  rw [res, map_sum]
  funext i
  simp only [mulVec, dotProduct, Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro j _
  change E i j * x j = x j * β.repr (IntermediateField.inclusion h (α j)) i
  rw [hE i j, mul_comm]

/-- Pairing with the child sharp rows computes the normalized relative trace. -/
theorem primePowerRelativeTraceWrite_spec (hT : IsMultiplicationTable β T)
    (hU : IsMultiplicationTable α U)
    (hE : ∀ i j, E i j = β.repr (IntermediateField.inclusion h (α j)) i)
    (x : Fin m → ℚ) :
    letI : Algebra F L := (IntermediateField.inclusion h).toRingHom.toAlgebra
    α.equivFun.symm (periodRelativeTraceWrite T E (primePowerSharpRows U) x) =
      (finrank F L : F)⁻¹ * Algebra.trace F L (β.equivFun.symm x) := by
  let : Algebra F L := (IntermediateField.inclusion h).toRingHom.toAlgebra
  let : IsScalarTower ℚ F L := IsScalarTower.of_algHom (IntermediateField.inclusion h)
  let : FiniteDimensional F L := FiniteDimensional.right ℚ F L
  let y := β.equivFun.symm x
  apply α.equivFun.injective
  rw [LinearEquiv.apply_symm_apply]
  funext i
  unfold periodRelativeTraceWrite
  rw [periodNormalizedTrace_eq_of_table hT, decode_periodProduct_of_table hT,
    primePowerInclusion_mulVec hE, primePowerSharpRows_eq hU]
  change tr ((algebraMap F L ((n : ℚ) • α.traceDual i)) * y) =
    α.repr ((finrank F L : F)⁻¹ * Algebra.trace F L y) i
  have rhs := α.traceDual.traceDual_repr_apply
    ((finrank F L : F)⁻¹ * Algebra.trace F L y) i
  rw [α.traceDual_traceDual, Algebra.traceForm_apply] at rhs
  rw [rhs]
  have nF : finrank ℚ F = n := by rw [finrank_eq_card_basis α, Fintype.card_fin]
  have d0 : (finrank F L : ℚ) ≠ 0 := Nat.cast_ne_zero.2 finrank_pos.ne'
  have n0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (nF ▸ (finrank_pos (R := ℚ) (M := F)).ne')
  rw [QL.tr_apply, ← finrank_mul_finrank ℚ F L, nF, Nat.cast_mul, ← Algebra.trace_trace (S := F) (T := L)]
  have move : Algebra.trace F L ((algebraMap F L ((n : ℚ) • α.traceDual i)) * y) =
      (n : ℚ) • (Algebra.trace F L y * α.traceDual i) := by
    rw [← Algebra.smul_def, map_smul, smul_assoc, Algebra.smul_def (α.traceDual i), mul_comm]
    rfl
  rw [move, map_smul, smul_eq_mul]
  have sc : (finrank F L : F)⁻¹ * Algebra.trace F L y * α.traceDual i =
      (finrank F L : ℚ)⁻¹ • (Algebra.trace F L y * α.traceDual i) := by
    rw [Algebra.smul_def, map_inv₀, map_natCast, mul_assoc]
  rw [sc, map_smul, smul_eq_mul]
  field_simp

theorem primePowerRelativePlaneGram_spec {d : ℕ}
    (hT : IsMultiplicationTable β T) (hU : IsMultiplicationTable α U)
    (hE : ∀ i j, E i j = β.repr (IntermediateField.inclusion h (α j)) i)
    (ids : Fin d → Fin m) (G : Matrix (Fin 2) (Fin 2) (Fin m → ℚ)) :
    letI : Algebra F L := (IntermediateField.inclusion h).toRingHom.toAlgebra
    ∀ (b : Basis (Fin d) F L), (∀ j, b j = β (ids j)) →
    (periodRelativePlaneGram T E (primePowerSharpRows U) ids G).map α.equivFun.symm =
      periodRelativeTraceGram (periodRelativePlaneBasis b) (G.map β.equivFun.symm) := by
  intro b hb
  let : Algebra F L := (IntermediateField.inclusion h).toRingHom.toAlgebra
  classical
  have single (k : Fin m) : β.equivFun.symm (Pi.single k (1 : ℚ)) = β k := by
    rw [Basis.equivFun_symm_apply, Finset.sum_eq_single k]
    · simp
    · intro j _ ne
      simp [Pi.single_eq_of_ne ne]
    · simp
  ext a c
  obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective a
  obtain ⟨⟨k,l⟩,rfl⟩ := finProdFinEquiv.surjective c
  simp only [periodRelativePlaneGram, Matrix.map_apply, Matrix.of_apply, Equiv.symm_apply_apply,
    periodRelativeTraceGram, periodRelativePlaneBasis_apply]
  rw [primePowerRelativeTraceWrite_spec hT hU hE, decode_periodProduct_of_table hT,
    decode_periodProduct_of_table hT, single, single, ← hb j, ← hb l]
  rw [single_dotProduct, mulVec_single]
  rfl

end PrimeFiltration
