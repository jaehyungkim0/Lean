import PrimeFiltration.PeriodWeylMajorantEntries
import PrimeFiltration.PeriodRoundingTraceHeight

namespace PrimeFiltration.OneField

open QL QL.P01 QL.Shape Matrix Module NumberField

variable {p n r δ : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {E : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ E} {A : Fin n → Finset (ZMod p)}

private theorem periodTraceGram_smul_write (hz : IsPrimitiveRoot ζ p)
    (pres : IsPeriodPresentation ζ E θ A) (size : ∀ i, (A i).card = finrank E K)
    (s : ℚ) (B : WrittenCovariance (n := n) (r := r)) :
    let T := periodMultiplicationTable p (fun a => (A a).image ZMod.val)
    periodTraceGram T (s • B) = s • periodTraceGram T B := by
  intro T
  apply Matrix.ext
  rintro ⟨i,a⟩ ⟨j,b⟩
  rw [Matrix.smul_apply, periodTraceGram_entry hz pres size, periodTraceGram_entry hz pres size,
    Matrix.smul_apply, map_smul, mul_smul_comm, map_smul]

theorem periodImprovementEntryBound_smul (hz : IsPrimitiveRoot ζ p)
    (pres : IsPeriodPresentation ζ E θ A) (size : ∀ i, (A i).card = finrank E K)
    (D : Matrix (Fin n) (Fin n) ℚ) {s : ℚ} (hs : 0 ≤ s) (B : WrittenCovariance (n := n) (r := r)) :
    let T := periodMultiplicationTable p (fun a => (A a).image ZMod.val)
    periodImprovementEntryBound T D (s • B) = s * periodImprovementEntryBound T D B := by
  intro T
  simp only [periodImprovementEntryBound]
  rw [periodTraceGram_smul_write hz pres size, Matrix.trace_smul, smul_eq_mul, abs_mul, abs_of_nonneg hs]
  ring

/-- An explicit lower scale for any majorant on this written Weyl lattice.
Its numerator and denominator are computed from the fixed comparison metric. -/
noncomputable def writtenWeylScaleLower {n r : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (D : Matrix (Fin n) (Fin n) ℚ) (W : WrittenLattice n r) : ℚ :=
  (1 + writtenImprovementIntegralDenom W *
    periodImprovementEntryBound T D ((r : ℚ) • W.2))⁻¹

theorem writtenWeylScaleLower_pos {n r : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (D : Matrix (Fin n) (Fin n) ℚ) (W : WrittenLattice n r) :
    0 < writtenWeylScaleLower T D W := by
  unfold writtenWeylScaleLower periodImprovementEntryBound
  positivity

theorem writtenWeylScaleLower_poly {Γ : Ctx} {n r : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ} {D : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℚ}
    {W : ∀ i, WrittenLattice (n i) (r i)} (hn : PolyU Γ n) (hr : PolyU Γ r)
    (hT : Poly Γ T) (hD : Poly Γ D) (hW : Poly Γ W) :
    Poly Γ fun i => writtenWeylScaleLower (T i) (D i) (W i) :=
  ((Poly.const 1).rat_add
    ((writtenImprovementIntegralDenom_poly hn hr hW).rat_natCast.rat_mul
      (periodImprovementEntryBound_poly hn hT hD (by poly)))).rat_inv

set_option maxHeartbeats 1500000 in
theorem writtenWeylScaleLower_le (hz : IsPrimitiveRoot ζ p)
    (pres : IsPeriodPresentation ζ E θ A) (size : ∀ i, (A i).card = finrank E K)
    (realField : ∀ w : E →+* ℂ, ∃ v : E →+* ℝ, w = Complex.ofRealHom.comp v)
    (x : WrittenLattice n δ) (U : LatData E (Fin δ)) (hx : IsEncodingOf θ x U.lat)
    (v₀ : Place E) (δpos : 0 < δ) (ν : Shape δ) (e : Fin r ≃ SST ν)
    (c : WrittenNormalizedMajorant n r)
    (good : (U.weylN ν).IsMajorized
      ⟨decodeTableauForm θ e c.1, decodeTableauForm θ e c.2.1, c.2.2⟩) :
    let T := periodMultiplicationTable p (fun a => (A a).image ZMod.val)
    let D := Matrix.of (periodSharpRows p n (writeCells A))
    writtenWeylScaleLower T D (writtenWeylLattice T x ν e) ≤ c.2.2 := by
  intro T D
  let W := writtenWeylLattice T x ν e
  let b := periodImprovementEntryBound T D ((r : ℚ) • W.2)
  let s := c.2.2
  let d := writtenImprovementIntegralDenom W
  have spos : 0 < s := good.s_pos
  have scale : (s*r : ℚ) • W.2 = s • ((r : ℚ) • W.2) := (smul_smul _ _ _).symm
  have cap : periodImprovementEntryBound T D ((s*r : ℚ) • W.2) = s*b := by
    rw [scale, periodImprovementEntryBound_smul hz pres size D spos.le]
  have h := (writtenWeylMajorant_entries hz pres size realField x U hx v₀ δpos ν e c s le_rfl good).1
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
  change (c.1 i i j).den ≤ d ∧ |c.1 i i j| ≤ periodImprovementEntryBound T D ((s*r : ℚ) • W.2) at hentry
  have raw : (d : ℚ)⁻¹ ≤ s*b := by
    have pdq : (0 : ℚ) < ((c.1 i i j).den : ℚ) := by exact_mod_cast (c.1 i i j).den_pos
    have dq : ((c.1 i i j).den : ℚ) ≤ d := by exact_mod_cast hentry.1
    refine (inv_anti₀ pdq dq).trans ?_
    exact (Rat.inv_den_le_abs (K := ℚ) hj).trans (hentry.2.trans_eq cap)
  have denpos : (0 : ℚ) < d := by exact_mod_cast (c.1 i i j).den_pos.trans_le hentry.1
  have k : 1 ≤ (d : ℚ) * (s*b) := (inv_le_iff_one_le_mul₀' denpos).1 raw
  change (1 + (d : ℚ)*b)⁻¹ ≤ s
  have sign : 0 < 1+(d : ℚ)*b := by
    unfold b periodImprovementEntryBound
    positivity
  exact (inv_le_iff_one_le_mul₀ sign).2 (by nlinarith only [k,spos])

end PrimeFiltration.OneField
