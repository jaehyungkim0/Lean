import PrimeFiltration.PrimePowerLatticeAnswer
import PrimeFiltration.PrimePowerRounding
import PrimeFiltration.PeriodImprovementNormalizeSpec

namespace PrimeFiltration

open QL Matrix NumberField Finset Module OneField
open scoped MatrixOrder

/-- The dyadic reset mesh, using the ambient conductor and the trace
Gram of the actual identity in the period basis. -/
noncomputable def primePowerNormalizeGrid {n r : ℕ} (m : ℕ)
    (table : Fin n → Fin n → Fin n → ℚ) (T : WrittenCovariance (n := n) (r := r)) (s : ℚ) : ℕ :=
  2 ^ ceilLog (2*(r : ℚ)*m/(s*periodMetricLowerWithIdentity table (primePowerLatticeIdentity table) T))

/-- Reset the metric while keeping the integral form and new majorant bound. -/
noncomputable def primePowerImprovementNormalize {n r : ℕ} (m : ℕ)
    (table : Fin n → Fin n → Fin n → ℚ) (T : WrittenCovariance (n := n) (r := r)) (s' : ℚ)
    (c : WrittenCovariance (n := n) (r := r) × WrittenCovariance (n := n) (r := r) × ℚ) :=
  (c.1, resetMetric (primePowerNormalizeGrid m table T c.2.2) c.2.2 c.2.1 T, s')

variable {m n r : ℕ} [NeZero m] {K : Type} [Field K] [NumberField K] {ζ : K}
    {E : IntermediateField ℚ K} [IsTotallyReal E]
    {θ : Basis (Fin n) ℚ E} {A : Fin n → Finset (ZMod m)} {table : Fin n → Fin n → Fin n → ℚ}

set_option maxHeartbeats 1000000 in
theorem primePowerNormalize_between (hz : IsPrimitiveRoot ζ m)
    (pres : IsPrimePowerPeriodPresentation ζ E θ A)
    (hT : IsMultiplicationTable θ table)
    (hOne : θ.equivFun.symm (fun i => (primePowerUnitRow table i : ℚ)) = 1)
    {I : Type} [Fintype I] [DecidableEq I] (e : Fin r ≃ I)
    (G T : WrittenCovariance (n := n) (r := r))
    (Gpos : TotPos (decodeTableauForm θ e G)) (Tpos : TotPos (decodeTableauForm θ e T))
    {s : ℚ} (hs : 0 < s) :
    let Q := primePowerNormalizeGrid m table T s
    let base := decodeTableauForm θ e G + (s : E) • decodeTableauForm θ e T
    let reset := decodeTableauForm θ e (resetMetric Q s G T)
    TotLe base reset ∧ TotLe reset (((5/3 : ℚ) : E) • base) := by
  classical
  intro Q base reset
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
  have card : Fintype.card (Fin n) = Fintype.card (Place E) := by
    rw [Fintype.card_fin, card_place, finrank_eq_card_basis θ, Fintype.card_fin]
  let places := Fintype.equivOfCardEq card
  let J : WrittenCovariance (n := n) (r := r) := primePowerLatticeIdentity table
  have identity : J.map θ.equivFun.symm = 1 := by
    apply Matrix.ext
    intro i j
    by_cases eq : i = j
    · subst j
      simpa only [J, primePowerLatticeIdentity, Matrix.of_apply, Matrix.map_apply, ite_true, Matrix.one_apply_eq]
        using hOne
    · simp only [J, primePowerLatticeIdentity, Matrix.of_apply, Matrix.map_apply,
        ite_eq_right eq, Matrix.one_apply_ne eq]
      exact θ.equivFun.symm.map_zero
  obtain ⟨τpos, lower⟩ := periodMetricLowerWithIdentity_spec hT places J T identity ipos
  let τ := periodMetricLowerWithIdentity table J T
  have Qpos : 0 < Q := by unfold Q primePowerNormalizeGrid; positivity
  have step : 2*(r : ℝ)*m/((s : ℝ)*(τ : ℝ)) ≤ (Q : ℝ) := by
    have low := le_two_pow_ceilLog (2*(r : ℚ)*m/(s*τ))
    change _ ≤ ((primePowerNormalizeGrid m table T s : ℕ) : ℝ)
    unfold primePowerNormalizeGrid
    exact_mod_cast low
  have mesh : (r : ℝ)*(m/(2*(Q : ℝ))) ≤ (s : ℝ)*(τ : ℝ)/4 := by
    have hQ : (0 : ℝ) < Q := Nat.cast_pos.2 Qpos
    rw [div_le_iff₀ (mul_pos (Rat.cast_pos.2 hs) (Rat.cast_pos.2 τpos))] at step
    rw [← mul_div_assoc, div_le_iff₀ (by positivity : (0 : ℝ) < 2*Q)]
    nlinarith only [step]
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
    change quad ((τ : ℝ) • (1 : Matrix (Fin r) (Fin r) ℝ)) z ≤ quad (evaluate θ v T) z at τbound
    have bound : (τ : ℝ)*energy z ≤ z ⬝ᵥ evaluate θ v T *ᵥ z := by
      simpa only [quad_apply, smul_mulVec, dotProduct_smul, smul_eq_mul, one_mulVec, energyEq] using τbound
    have h := resetMetricQuality_withError m v Q (primePower_entryMeshError hz pres v Q Qpos) s hs.le G T
      (τ : ℝ) mesh z ((gpos v).posSemidef.dotProduct_mulVec_nonneg z)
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
theorem primePowerImprovementNormalize_spec (hz : IsPrimitiveRoot ζ m)
    (pres : IsPrimePowerPeriodPresentation ζ E θ A)
    (hT : IsMultiplicationTable θ table)
    (hOne : θ.equivFun.symm (fun i => (primePowerUnitRow table i : ℚ)) = 1)
    {I : Type} [Fintype I] [DecidableEq I] (e : Fin r ≃ I) (L : NLat E I)
    (T φ G : WrittenCovariance (n := n) (r := r)) (tEq : decodeTableauForm θ e T = L.T)
    (s s' : ℚ) (hs : 4*s ≤ s')
    (major : L.IsMajorized ⟨decodeTableauForm θ e φ, decodeTableauForm θ e G, s⟩) :
    let out := primePowerImprovementNormalize m table T s' (φ,G,s)
    L.IsMajorized ⟨decodeTableauForm θ e out.1, decodeTableauForm θ e out.2.1, out.2.2⟩ := by
  intro out
  let base := decodeTableauForm θ e G + (s : E) • L.T
  let Gnew := decodeTableauForm θ e out.2.1
  have Tpos : TotPos (decodeTableauForm θ e T) := tEq ▸ L.totPos
  obtain ⟨lo,hi⟩ := primePowerNormalize_between hz pres hT hOne e G T major.pos Tpos major.s_pos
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

theorem primePowerNormalizeGrid_poly {Γ : Ctx} {n r p : Γ.ι → ℕ}
    {table : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {T : ∀ i, WrittenCovariance (n := n i) (r := r i)} {s : Γ.ι → ℚ}
    (hn : PolyU Γ n) (hr : PolyU Γ r) (hp : Poly Γ p) (hT : Poly Γ T)
    (htable : Poly Γ table) (hs : Poly Γ s) :
    Poly Γ fun i => primePowerNormalizeGrid (p i) (table i) (T i) (s i) := by
  have lo := periodMetricLowerWithIdentity_poly hn hr htable
    (primePowerLatticeIdentity_poly hn hr htable) hT
  have ratio := ((Poly.const (2 : ℚ)).rat_mul hr.toPoly.rat_natCast).rat_mul hp.rat_natCast
  exact (Poly.const 2).nat_pow (polyU_ceilLog (ratio.rat_div (hs.rat_mul lo)))

theorem primePowerImprovementNormalize_poly {Γ : Ctx} {n r p : Γ.ι → ℕ}
    {table : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {T φ G : ∀ i, WrittenCovariance (n := n i) (r := r i)} {s s' : Γ.ι → ℚ}
    (hn : PolyU Γ n) (hr : PolyU Γ r) (hp : Poly Γ p) (hT : Poly Γ T)
    (htable : Poly Γ table) (hφ : Poly Γ φ) (hG : Poly Γ G) (hs : Poly Γ s) (hs' : Poly Γ s') :
    Poly Γ fun i => primePowerImprovementNormalize (p i) (table i) (T i) (s' i) (φ i,G i,s i) := by
  let Q := fun i => primePowerNormalizeGrid (p i) (table i) (T i) (s i)
  have grid : Poly Γ Q := primePowerNormalizeGrid_poly hn hr hp hT htable hs
  have reset : Poly Γ fun i => resetMetric (Q i) (s i) (G i) (T i) := by
    let Δ₁ := Γ.all fun i => Fin (r i)
    let Δ₂ := Δ₁.all fun i => Fin (r i.1)
    let Δ₃ := Δ₂.all fun i => Fin (n i.1.1)
    apply Poly.lam (PolyEnum.fin hr)
    apply Poly.lam (Γ := Δ₁) (PolyEnum.fin hr).weaken
    apply Poly.lam (Γ := Δ₂) (PolyEnum.fin hn).weaken.weaken
    dsimp only [resetMetric, roundedEntry, gridNumerator]
    have i : Poly Δ₃ fun v => v.1.1.2.1 := Poly.var.weaken.weaken
    have j : Poly Δ₃ fun v => v.1.2.1 := Poly.var.weaken
    have k : Poly Δ₃ fun v => v.2.1 := Poly.var
    have a := ((hG.weaken.weaken.weaken.app i).app j).app k
    have b := ((hT.weaken.weaken.weaken.app i).app j).app k
    have x := a.rat_add (hs.weaken.weaken.weaken.rat_mul b)
    have q : Poly Δ₃ fun v => (Q v.1.1.1 : ℚ) := grid.weaken.weaken.weaken.rat_natCast
    exact (Poly.const (4/3 : ℚ)).rat_mul
      (((q.rat_mul x).rat_add (Poly.const (1/2 : ℚ))).rat_floor.rat_intCast.rat_div q)
  exact hφ.mk (reset.mk hs')

end PrimeFiltration
