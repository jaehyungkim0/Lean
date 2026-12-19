import PrimeFiltration.TableImprovementOuterBounds


namespace PrimeFiltration

open QL QL.P01 QL.Shape Matrix Module NumberField OneField

variable {n r δ : ℕ} {E : Type} [Field E] [NumberField E]
    {θ : Basis (Fin n) ℚ E} {T : Fin n → Fin n → Fin n → ℚ}

private theorem tableTraceGram_smul (hT : IsMultiplicationTable θ T)
    (s : ℚ) (B : WrittenCovariance (n := n) (r := r)) :
    periodTraceGram T (s • B) = s • periodTraceGram T B := by
  apply Matrix.ext
  rintro ⟨i,a⟩ ⟨j,b⟩
  rw [Matrix.smul_apply, tableTraceGram_entry hT, tableTraceGram_entry hT,
    Matrix.smul_apply, map_smul, mul_smul_comm, map_smul]

theorem tableImprovementEntryBound_smul (hT : IsMultiplicationTable θ T)
    (one : Fin n → ℚ) {s : ℚ} (hs : 0 ≤ s) (B : WrittenCovariance (n := n) (r := r)) :
    tableImprovementEntryBound T one (s • B) = s * tableImprovementEntryBound T one B := by
  simp only [tableImprovementEntryBound]
  rw [tableTraceGram_smul hT, Matrix.trace_smul, smul_eq_mul, abs_mul, abs_of_nonneg hs]
  ring

/-- An explicit lower scale for any majorant on this written Weyl lattice.
Its numerator and denominator are computed from the fixed comparison metric. -/
noncomputable def tableWeylScaleLower {n r : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (one : Fin n → ℚ) (W : WrittenLattice n r) : ℚ :=
  (1 + writtenImprovementIntegralDenom W *
    tableImprovementEntryBound T one ((r : ℚ) • W.2))⁻¹

theorem tableWeylScaleLower_pos {n r : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (one : Fin n → ℚ) (W : WrittenLattice n r) :
    0 < tableWeylScaleLower T one W := by
  unfold tableWeylScaleLower tableImprovementEntryBound
  positivity

theorem tableWeylScaleLower_poly {Γ : Ctx} {n r : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ} {one : ∀ i, Fin (n i) → ℚ}
    {W : ∀ i, WrittenLattice (n i) (r i)} (hn : PolyU Γ n) (hr : PolyU Γ r)
    (hT : Poly Γ T) (ho : Poly Γ one) (hW : Poly Γ W) :
    Poly Γ fun i => tableWeylScaleLower (T i) (one i) (W i) :=
  ((QL.Poly.const 1).rat_add
    ((writtenImprovementIntegralDenom_poly hn hr hW).rat_natCast.rat_mul
      (tableImprovementEntryBound_poly hn hT ho (by poly)))).rat_inv

set_option maxHeartbeats 1500000 in
theorem tableWeylScaleLower_le [IsTotallyReal E] (hT : IsMultiplicationTable θ T)
    (one : Fin n → ℚ) (hOne : θ.equivFun.symm one = 1)
    (B₀ : Basis (Fin n) ℤ (𝓞 E)) (hB₀ : ∀ j, (B₀ j : E) = θ j)
    (x : WrittenLattice n δ) (U : LatData E (Fin δ)) (hx : IsEncodingOf θ x U.lat)
    (v₀ : Place E) (ν : Shape δ) (e : Fin r ≃ SST ν)
    (c : WrittenNormalizedMajorant n r)
    (good : (U.weylN ν).IsMajorized
      ⟨decodeTableauForm θ e c.1, decodeTableauForm θ e c.2.1, c.2.2⟩) :
    tableWeylScaleLower T one (tableWrittenWeylLattice T one x ν e) ≤ c.2.2 := by
  let W := tableWrittenWeylLattice T one x ν e
  let b := tableImprovementEntryBound T one ((r : ℚ) • W.2)
  let s := c.2.2
  let d := writtenImprovementIntegralDenom W
  have spos : 0 < s := good.s_pos
  have scale : (s*r : ℚ) • W.2 = s • ((r : ℚ) • W.2) := (smul_smul _ _ _).symm
  have cap : tableImprovementEntryBound T one ((s*r : ℚ) • W.2) = s*b := by
    rw [scale, tableImprovementEntryBound_smul hT one spos.le]
  have h := (tableWeylMajorant_entries hT one hOne B₀ hB₀ x U hx v₀ ν e c s le_rfl good).1
  have nonempty : Nonempty (Fin r) := Nonempty.map e.symm inferInstance
  let i := Classical.choice nonempty
  have pd : 0 < ((decodeTableauForm θ e c.1).map v₀) (e i) (e i) :=
    (good.integral.totPos v₀).diag_pos
  have notZero : c.1 i i ≠ 0 := by
    intro eq
    have bad : ((decodeTableauForm θ e c.1).map v₀) (e i) (e i) = 0 := by
      simp only [Matrix.map_apply, decodeTableauForm, e.symm_apply_apply, eq, map_zero]
    exact (ne_of_gt pd) bad
  obtain ⟨j,hj⟩ : ∃ j, c.1 i i j ≠ 0 := by
    by_contra h
    exact notZero (funext fun j => not_ne_iff.1 (not_exists.1 h j))
  have hentry := h i i j
  change (c.1 i i j).den ≤ d ∧ |c.1 i i j| ≤ tableImprovementEntryBound T one ((s*r : ℚ) • W.2) at hentry
  have raw : (d : ℚ)⁻¹ ≤ s*b := by
    have pdq : (0 : ℚ) < ((c.1 i i j).den : ℚ) := by exact_mod_cast (c.1 i i j).den_pos
    have dq : ((c.1 i i j).den : ℚ) ≤ d := by exact_mod_cast hentry.1
    refine (inv_anti₀ pdq dq).trans ?_
    exact (Rat.inv_den_le_abs (K := ℚ) hj).trans (hentry.2.trans_eq cap)
  have denpos : (0 : ℚ) < d := by exact_mod_cast (c.1 i i j).den_pos.trans_le hentry.1
  have k : 1 ≤ (d : ℚ) * (s*b) := (inv_le_iff_one_le_mul₀' denpos).1 raw
  change (1 + (d : ℚ)*b)⁻¹ ≤ s
  have sign : 0 < 1+(d : ℚ)*b := by
    unfold b tableImprovementEntryBound
    positivity
  exact (inv_le_iff_one_le_mul₀ sign).2 (by nlinarith only [k,spos])

end PrimeFiltration
