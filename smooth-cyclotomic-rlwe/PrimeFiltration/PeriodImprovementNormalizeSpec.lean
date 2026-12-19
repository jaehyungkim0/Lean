import PrimeFiltration.PeriodImprovementNormalize
import QL.P01.Major.Basic

namespace PrimeFiltration.OneField

open QL Matrix NumberField Finset Module
open scoped MatrixOrder

variable {p n r : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {E : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ E} {A : Fin n → Finset (ZMod p)}

set_option maxHeartbeats 1000000 in
theorem periodNormalize_between (hz : IsPrimitiveRoot ζ p)
    (pres : IsPeriodPresentation ζ E θ A) (size : ∀ i, (A i).card = Module.finrank E K)
    (realField : ∀ w : E →+* ℂ, ∃ v : E →+* ℝ, w = Complex.ofRealHom.comp v)
    {I : Type} [Fintype I] [DecidableEq I] (e : Fin r ≃ I)
    (G T : WrittenCovariance (n := n) (r := r))
    (Gpos : TotPos (decodeTableauForm θ e G)) (Tpos : TotPos (decodeTableauForm θ e T))
    {s : ℚ} (hs : 0 < s) :
    let table := periodMultiplicationTable p (fun a => (A a).image ZMod.val)
    let Q := periodNormalizeGrid p table T s
    let base := decodeTableauForm θ e G + (s : E) • decodeTableauForm θ e T
    let reset := decodeTableauForm θ e (resetMetric Q s G T)
    TotLe base reset ∧ TotLe reset (((5/3 : ℚ) : E) • base) := by
  classical
  intro table Q base reset
  have reindex (B : WrittenCovariance (n := n) (r := r)) (v : Place E) :
      evaluate θ v B = ((decodeTableauForm θ e B).map v).submatrix e e := by
    ext i j
    simp only [evaluate, Matrix.map_apply, decodeTableauForm, Matrix.submatrix_apply, e.symm_apply_apply]
  have ipos (v : Place E) : (evaluate θ v T).PosDef := by
    rw [reindex]
    exact (Tpos v).submatrix e.injective
  have gpos (v : Place E) : (evaluate θ v G).PosDef := by
    rw [reindex]
    exact (Gpos v).submatrix e.injective
  obtain ⟨τpos, lower⟩ := periodMetricLower_spec hz pres size realField T ipos
  obtain ⟨Qpos, mesh⟩ := periodNormalizeGrid_spec p table T hs τpos
  let M (v : Place E) := evaluate θ v G + (s : ℝ) • evaluate θ v T
  let R (v : Place E) := evaluate θ v (resetMetric Q s G T)
  have shell (v : Place E) : (base.map v).submatrix e e = M v := by
    rw [show base = decodeTableauForm θ e G + (s : E) • decodeTableauForm θ e T from rfl]
    rw [Matrix.map_add _ (map_add v), Matrix.map_smul_ringHom, map_ratCast]
    change _ = evaluate θ v G + (s : ℝ) • evaluate θ v T
    rw [reindex, reindex]
    rfl
  have Hsymm (v : Place E) (B : WrittenCovariance (n := n) (r := r))
      (h : (evaluate θ v B).IsSymm) : B.IsSymm := by
    apply Matrix.IsSymm.ext
    intro i j
    exact θ.equivFun.symm.injective (v.injective (h.apply i j))
  have resetSymm (v : Place E) : (R v).IsSymm := by
    have g := Hsymm v G (gpos v).isSymm
    have t := Hsymm v T (ipos v).isSymm
    apply Matrix.IsSymm.ext
    intro i j
    change v (θ.equivFun.symm (resetMetric Q s G T j i)) =
      v (θ.equivFun.symm (resetMetric Q s G T i j))
    have eq : resetMetric Q s G T j i = resetMetric Q s G T i j :=
      congrArg₂ (fun (g t : Fin n → ℚ) k =>
        (4/3 : ℚ)*roundedEntry Q (fun l => g l + s*t l) k) (g.apply i j) (t.apply i j)
    exact congrArg (fun w => v (θ.equivFun.symm w)) eq
  have mSym (v : Place E) : (M v).IsSymm :=
    (gpos v).isSymm.add ((ipos v).isSymm.smul _)
  have geom (v : Place E) (z : Fin r → ℝ) :
      quad (M v) z ≤ quad (R v) z ∧ quad (R v) z ≤ quad ((5/3 : ℝ) • M v) z := by
    have τbound := quad_mono (lower v) z
    have energyEq : energy z = z ⬝ᵥ z := by simp [energy, dotProduct, pow_two]
    change quad ((periodMetricLower table T : ℝ) • (1 : Matrix (Fin r) (Fin r) ℝ)) z ≤ quad (evaluate θ v T) z at τbound
    have bound : (periodMetricLower table T : ℝ)*energy z ≤ z ⬝ᵥ evaluate θ v T *ᵥ z := by
      simpa only [quad_apply, smul_mulVec, dotProduct_smul, smul_eq_mul, one_mulVec, energyEq] using τbound
    have h := resetMetricQuality hz pres v Q Qpos s hs.le G T
      (periodMetricLower table T : ℝ) mesh z ((gpos v).posSemidef.dotProduct_mulVec_nonneg z)
      bound
    simpa only [M, R, quad_apply, add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul, smul_eq_mul] using h
  refine ⟨fun v => (Matrix.submatrix_le_iff e).1 ?_, fun v => (Matrix.submatrix_le_iff e).1 ?_⟩
  · rw [shell, ← reindex]
    exact le_of_quad (mSym v) (resetSymm v) (fun z => (geom v z).1)
  · rw [Matrix.map_smul_ringHom, map_ratCast, Rat.cast_div, Rat.cast_ofNat]
    change (reset.map v).submatrix e e ≤ (5/3 : ℝ) • (base.map v).submatrix e e
    rw [shell, ← reindex]
    exact le_of_quad (resetSymm v) ((mSym v).smul _) (fun z => (geom v z).2)

set_option maxHeartbeats 1000000 in
/-- Normalizing the raw form preserves its integral component and makes
the majorant valid at the requested new bound. -/
theorem writtenImprovementNormalize_spec (hz : IsPrimitiveRoot ζ p)
    (pres : IsPeriodPresentation ζ E θ A) (size : ∀ i, (A i).card = Module.finrank E K)
    (realField : ∀ w : E →+* ℂ, ∃ v : E →+* ℝ, w = Complex.ofRealHom.comp v)
    {I : Type} [Fintype I] [DecidableEq I] (e : Fin r ≃ I) (L : NLat E I)
    (T φ G : WrittenCovariance (n := n) (r := r)) (tEq : decodeTableauForm θ e T = L.T)
    (s s' : ℚ) (hs : 4*s ≤ s')
    (major : L.IsMajorized ⟨decodeTableauForm θ e φ, decodeTableauForm θ e G, s⟩) :
    let table := periodMultiplicationTable p (fun a => (A a).image ZMod.val)
    let out := writtenImprovementNormalize p table T s' (φ,G,s)
    L.IsMajorized ⟨decodeTableauForm θ e out.1, decodeTableauForm θ e out.2.1, out.2.2⟩ := by
  intro table out
  let base := decodeTableauForm θ e G + (s : E) • L.T
  let Gnew := decodeTableauForm θ e out.2.1
  have Tpos : TotPos (decodeTableauForm θ e T) := tEq ▸ L.totPos
  obtain ⟨lo,hi⟩ := periodNormalize_between hz pres size realField e G T major.pos Tpos major.s_pos
  change TotLe (decodeTableauForm θ e G + (s : E) • decodeTableauForm θ e T) Gnew at lo
  change TotLe Gnew (((5/3 : ℚ) : E) • (decodeTableauForm θ e G + (s : E) • decodeTableauForm θ e T)) at hi
  rw [tEq] at lo hi
  have baseMap (v : Place E) : base.map v = (decodeTableauForm θ e G).map v + (s : ℝ) • L.T.map v := by
    dsimp only [base]
    rw [Matrix.map_add _ (map_add v), Matrix.map_smul_ringHom, map_ratCast]
  have oldLe : TotLe (decodeTableauForm θ e G) Gnew := fun v =>
    (le_add_of_nonneg_right ((L.totPos v).posSemidef.smul (Rat.cast_nonneg.2 major.s_pos.le)).nonneg |>.trans
      (baseMap v ▸ lo v))
  have hsr : (0 : ℝ) < s := Rat.cast_pos.2 major.s_pos
  have target : (4 : ℝ)*s ≤ s' := by exact_mod_cast hs
  have bound (v : Place E) : supForm (L.P v) (Gnew.map v) ≤ s' := by
    apply QL.supForm_le (by linarith)
    intro y hy
    refine (hermitianProduct_mono (hi v) y).trans ?_
    change hermitianProduct ((((5/3 : ℚ) : E) • base).map v) y ≤ (s' : ℝ)
    rw [Matrix.map_smul_ringHom, map_ratCast, baseMap, hermitianProduct_smul, map_add, Pi.add_apply,
      hermitianProduct_smul, L.unit v y hy, mul_one]
    have le : hermitianProduct ((decodeTableauForm θ e G).map v) y ≤ (s : ℝ) :=
      major.toTraceCond.herm_le hy
    norm_num only [Rat.cast_div, Rat.cast_ofNat]
    linarith
  exact {
    pos := oldLe.totPos major.pos
    s_pos := (mul_pos four_pos major.s_pos).trans_le hs
    trace_le v := (Matrix.trace_inv_mul_anti (major.pos v) (major.integral.totPos v).posSemidef (oldLe v)).trans
      (major.trace_le v)
    sup_le := bound
    integral := major.integral }

end PrimeFiltration.OneField
