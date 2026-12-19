import PrimeFiltration.RecoveryCertificate
import PrimeFiltration.RecoveryCongruences
import PrimeFiltration.SmoothTotientIntegralBasis
import QL.Lattice.Hermitian.Filtration.Scale
import QL.Lattice.Hermitian.Degree.Transport
import QL.Lattice.Hermitian.Degree.Covolume
import QL.Lattice.Hermitian.Module.Line

namespace PrimeFiltration

open QL NumberField Module Matrix

section Helpers

variable {F : Type} [Field F]

private theorem recoveryWeightMetric_squaredNormAt {r : ℕ}
    (weights : Fin r → ℚ) (pos : ∀ i, 0 < weights i) (v : Place F ℂ) (x : Fin r → F) :
    (recoveryWeightMetric weights pos).squaredNormAt v x =
      ∑ i : Fin r, (weights i : ℝ) * ‖v (x i)‖ ^ 2 := by
  change ((star (atPlace v x) ⬝ᵥ diagonal (fun i => (weights i : ℂ)) *ᵥ atPlace v x)).re = _
  simp only [dotProduct, mulVec_diagonal, atPlace, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (star (v (x i)) * ((weights i : ℂ) * v (x i))).re = _
  rw [← Complex.ofReal_ratCast, mul_left_comm, Complex.star_def, Complex.conj_mul',
    ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]

variable [NumberField F]

omit [NumberField F] in
private theorem moduleRank_span_singleton {r : ℕ} {x : Fin r → F} (hx : x ≠ 0) :
    QL.moduleRank (Submodule.span (𝓞 F) {x}) = 1 := by
  have hspan : Submodule.span F ((Submodule.span (𝓞 F) {x} : Submodule (𝓞 F) (Fin r → F)) : Set (Fin r → F)) =
      Submodule.span F {x} := by
    apply le_antisymm
    · rw [Submodule.span_le]
      intro y hy
      rw [SetLike.mem_coe, Submodule.mem_span_singleton] at hy
      obtain ⟨c, rfl⟩ := hy
      exact Submodule.smul_mem _ (c : F) (Submodule.subset_span (Set.mem_singleton x))
    · exact Submodule.span_mono (fun y hy => Submodule.subset_span hy)
  change finrank F (Submodule.span F ((Submodule.span (𝓞 F) {x} : Submodule (𝓞 F) (Fin r → F)) : Set (Fin r → F))) = 1
  rw [hspan, finrank_span_singleton hx]

private theorem metric_degree_span_singleton {r : ℕ} (h : Metric F (Fin r) ℂ)
    {x : Fin r → F} (hx : x ≠ 0) :
    h.degree (Submodule.span (𝓞 F) {x}) = -(mean fun v => Real.log (h.normAt v x)) := by
  rw [← idealLine_one x, h.deg_idealLine one_ne_zero hx]
  simp

private theorem metric_submoduleSlope_span_singleton {r : ℕ} (h : Metric F (Fin r) ℂ)
    {x : Fin r → F} (hx : x ≠ 0) :
    h.submoduleSlope (Submodule.span (𝓞 F) {x}) = -(mean fun v => Real.log (h.normAt v x)) := by
  rw [Metric.submoduleSlope, moduleRank_span_singleton hx, metric_degree_span_singleton h hx]
  simp

end Helpers

section ScalarModuleIsolation

/-- Lemma 19 (Scalar module isolation): if the planted ratio `a^2 / w` is strictly smaller than
the public minimum normalized determinant `recoveryDeterminant Λ`, then the first nonzero term of
the canonical filtration of the augmented lattice `X` is the rank-one module `𝓞 F · zStar`,
isolating `zStar` uniquely on the coordinate-one fiber. -/
theorem scalarModuleIsolation {F : Type} [Field F] [NumberField F] {q : ℕ} (hq : q ≠ 0)
    (A u : PrimeResidue F q) (wx wh wy : ℚ) (hx : 0 < wx) (hh : 0 < wh) (hy : 0 < wy)
    (w : ℝ) (hw : 0 < w) (hwSq : (wh : ℝ) = w ^ 2)
    (v e : 𝓞 F) (sample : primeReduce F q e - A * primeReduce F q v = u) :
    let publicWeight : Fin 2 → ℚ := ![wx, wy]
    let publicPos : ∀ i, 0 < publicWeight i := fun i => by
      fin_cases i <;> [exact hx; exact hy]
    let augmentedWeight : Fin 3 → ℚ := ![wx, wh, wy]
    let augmentedPos : ∀ i, 0 < augmentedWeight i := fun i => by
      fin_cases i <;> [exact hx; exact hh; exact hy]
    let Λ := recoveryGraphLattice (fun (_ : Fin 1) (_ : Fin 1) => A)
      (finSumFinEquiv (m := 1) (n := 1)).symm (recoveryWeightMetric publicWeight publicPos)
    let X := recoveryGraphLattice (fun (_ : Fin 1) (j : Fin 2) => ![A, u] j)
      (finSumFinEquiv (m := 2) (n := 1)).symm (recoveryWeightMetric augmentedWeight augmentedPos)
    let zStar : Fin 3 → F := ![(v : F), 1, (e : F)]
    let L := Submodule.span (𝓞 F) {zStar}
    let a := Real.exp (-X.metric.submoduleSlope L)
    a ^ 2 / w < recoveryDeterminant Λ →
      let W := X.degree.term 1
      W.val = L ∧ zStar ∈ W.val ∧ ∀ y ∈ W.val, y 1 = 1 → y = zStar := by
  classical
  intro publicWeight publicPos augmentedWeight augmentedPos Λ X zStar L a sep
  -- Basic facts about zStar and L
  have hzStar_ne : zStar ≠ 0 := by
    intro h
    have h1 := congrFun h 1
    simp [zStar] at h1
  have hzStar_mem : zStar ∈ X.carrierModule := by
    let z0 : Fin 2 ⊕ Fin 1 → 𝓞 F := Sum.elim ![v, (1 : 𝓞 F)] ![e]
    have hz0 : z0 ∈ primePublicCarrier (fun (_ : Fin 1) (j : Fin 2) => ![A, u] j) := by
      refine mem_primePublicCarrier.mpr ?_
      ext i
      fin_cases i
      simp only [z0, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Sum.elim_inl, Sum.elim_inr,
        Matrix.cons_val_zero, Matrix.cons_val_one, map_one, mul_one]
      rw [← sample]
      have h0 : (![e] : Fin 1 → 𝓞 F) ⟨0, Nat.zero_lt_one⟩ = e := rfl
      rw [h0]
      ring
    refine ⟨z0, hz0, ?_⟩
    ext i
    fin_cases i <;> rfl
  have hL_le : L ≤ X.carrierModule := Submodule.span_le.2 (Set.singleton_subset_iff.2 hzStar_mem)
  -- Every vector in X.carrierModule has integral coordinates
  have hX_int : ∀ y ∈ X.carrierModule, ∃ z : Fin 2 ⊕ Fin 1 → 𝓞 F,
      z ∈ primePublicCarrier (fun (_ : Fin 1) (j : Fin 2) => ![A, u] j) ∧
      recoveryGraphEmbedding (finSumFinEquiv (m := 2) (n := 1)).symm z = y := by
    intro y hy
    exact hy
  have hL_sat_prop : X.IsSaturated L := by
    refine ⟨hL_le, ?_⟩
    intro y hyX hySpan
    -- y ∈ span F L means y = c • zStar for some c : F
    have hspan_eq : Submodule.span F (L : Set (Fin 3 → F)) = Submodule.span F {zStar} := by
      apply le_antisymm
      · rw [Submodule.span_le]
        intro x hx
        rw [SetLike.mem_coe, Submodule.mem_span_singleton] at hx
        obtain ⟨c, rfl⟩ := hx
        exact Submodule.smul_mem _ (c : F) (Submodule.subset_span (Set.mem_singleton zStar))
      · exact Submodule.span_mono (fun x hx => Submodule.subset_span hx)
    change y ∈ Submodule.span F (L : Set (Fin 3 → F)) at hySpan
    rw [hspan_eq, Submodule.mem_span_singleton] at hySpan
    obtain ⟨c, rfl⟩ := hySpan
    obtain ⟨z, _, hz_eq⟩ := hX_int _ hyX
    have hc_eq : (z ((finSumFinEquiv (m := 2) (n := 1)).symm 1) : F) = c := by
      have h1 := congrFun hz_eq 1
      change (z ((finSumFinEquiv (m := 2) (n := 1)).symm 1) : F) = (c • zStar) 1 at h1
      simpa [zStar] using h1
    rw [Submodule.mem_span_singleton]
    refine ⟨z ((finSumFinEquiv (m := 2) (n := 1)).symm 1), ?_⟩
    ext i
    simp [Algebra.smul_def, hc_eq]
  let Lsat : X.Saturated := ⟨L, hL_sat_prop⟩
  have hL_rk : QL.moduleRank L = 1 := moduleRank_span_singleton hzStar_ne
  -- Show w ≤ a
  have ha_ge_w : w ≤ a := by
    have hnorm : ∀ σ : Place F ℂ, w ≤ X.metric.normAt σ zStar := by
      intro σ
      have hsq : w ^ 2 ≤ X.metric.squaredNormAt σ zStar := by
        change w ^ 2 ≤ (recoveryWeightMetric augmentedWeight augmentedPos).squaredNormAt σ zStar
        rw [recoveryWeightMetric_squaredNormAt, Fin.sum_univ_three]
        simp only [augmentedWeight, zStar, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, map_one, norm_one, one_pow,
          mul_one, hwSq]
        have h0 : 0 ≤ (wx : ℝ) * ‖σ (v : F)‖ ^ 2 := by positivity
        have h2 : 0 ≤ (wy : ℝ) * ‖σ (e : F)‖ ^ 2 := by positivity
        linarith
      rw [← Real.sqrt_sq hw.le]
      exact Real.sqrt_le_sqrt hsq
    have hlog : Real.log w ≤ -X.metric.submoduleSlope L := by
      rw [metric_submoduleSlope_span_singleton X.metric hzStar_ne, neg_neg]
      calc Real.log w = mean (fun _ : Place F ℂ => Real.log w) := (mean_const (Real.log w)).symm
        _ ≤ mean (fun σ : Place F ℂ => Real.log (X.metric.normAt σ zStar)) :=
          mean_le_mean fun σ => Real.log_le_log hw (hnorm σ)
    simpa [a, Real.exp_log hw] using Real.exp_le_exp.mpr hlog
  -- Let t := X.metric.submoduleSlope L and W := X.ge t
  let t : ℝ := X.metric.submoduleSlope L
  let W : X.Saturated := X.ge t
  have ht_eq : t = -Real.log a := by
    simp only [t, a, Real.log_exp, neg_neg]
  -- Since Lsat has rank 1, t ≤ X.degree.muMinOn ⊥ Lsat, so Lsat ≤ W
  have hL_muMin : (t : EReal) ≤ X.degree.muMinOn ⊥ Lsat := by
    rw [Degree.muMinOn]
    refine le_iInf₂ fun y hy => ?_
    have hy_rk : X.degree.rk y < 1 := by
      calc X.degree.rk y < X.degree.rk Lsat := X.degree.rk_strictMono hy.2
        _ = 1 := hL_rk
    have hy_bot : y = ⊥ := X.degree.eq_bot_of_rk (by omega)
    subst hy_bot
    rw [X.degree_slope_bot Lsat]
  have hLsat_le_W : Lsat ≤ W := X.degree.le_ge hL_muMin
  have hL_le_W : L ≤ W.1 := hLsat_le_W
  have hW_ne_bot : W ≠ ⊥ := by
    intro hWbot
    have hle : Lsat ≤ ⊥ := hWbot ▸ hLsat_le_W
    have hrk : X.degree.rk Lsat ≤ 0 := (X.degree.rk_mono hle).trans X.degree.rk_bot.le
    change QL.moduleRank L ≤ 0 at hrk
    omega
  -- Projection onto coordinate 1: π : Fin 3 → F to Fin 1 → F
  let πMat : Matrix (Fin 1) (Fin 3) F := Matrix.of fun _ j => if j = 1 then 1 else 0
  have hπ_mulVec : ∀ x : Fin 3 → F, πMat *ᵥ x = ![x 1] := by
    intro x
    ext i
    fin_cases i
    simp [πMat, Matrix.mulVec, dotProduct]
  let h1 : Metric F (Fin 1) ℂ := recoveryWeightMetric ![wh] (fun i => by fin_cases i; exact hh)
  have hπ_opLe : W.asLattice.OpLe πMat h1 (fun _ => 1) := by
    rw [W.asLattice.opLe_iff (fun _ => zero_le_one)]
    intro σ x _
    rw [one_pow, one_mul, hπ_mulVec]
    change (recoveryWeightMetric ![wh] _).squaredNormAt σ ![x 1] ≤
      (recoveryWeightMetric augmentedWeight augmentedPos).squaredNormAt σ x
    rw [recoveryWeightMetric_squaredNormAt, recoveryWeightMetric_squaredNormAt,
      Fin.sum_univ_one, Fin.sum_univ_three]
    simp only [augmentedWeight, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    have h0 : 0 ≤ (wx : ℝ) * ‖σ (x 0)‖ ^ 2 := by positivity
    have h2 : 0 ≤ (wy : ℝ) * ‖σ (x 2)‖ ^ 2 := by positivity
    linarith
  -- Image of W.1 under πMat is span (𝓞 F) {![(1 : F)]}
  have hπ_image : imageUnder πMat W.1 = Submodule.span (𝓞 F) {![(1 : F)]} := by
    apply le_antisymm
    · rintro y ⟨x, hxW, rfl⟩
      obtain ⟨z, _, hz_eq⟩ := hX_int x (W.2.le hxW)
      have hx1 : x 1 = (z ((finSumFinEquiv (m := 2) (n := 1)).symm 1) : F) := by
        have h1' := congrFun hz_eq 1
        exact h1'.symm
      change πMat *ᵥ x ∈ Submodule.span (𝓞 F) {![(1 : F)]}
      rw [hπ_mulVec, Submodule.mem_span_singleton]
      refine ⟨z ((finSumFinEquiv (m := 2) (n := 1)).symm 1), ?_⟩
      ext i
      fin_cases i
      simp [hx1, Algebra.smul_def]
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      refine ⟨zStar, hL_le_W (Submodule.subset_span (Set.mem_singleton zStar)), ?_⟩
      change πMat *ᵥ zStar = ![(1 : F)]
      rw [hπ_mulVec]
      ext i
      fin_cases i
      simp [zStar]
  -- Apply deg_sub_le_deg_imageUnder to W.asLattice and πMat
  have h_images := W.asLattice.deg_sub_le_deg_imageUnder (fun _ => one_pos) hπ_opLe
  set D : Submodule (𝓞 F) (Fin 3 → F) := W.asLattice.intersection (LinearMap.ker πMat.mulVecLin)
  have h1_ne : (![(1 : F)] : Fin 1 → F) ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    simp at h0
  have h_im_rk : QL.moduleRank (imageUnder πMat W.1) = 1 := by
    rw [hπ_image]
    exact moduleRank_span_singleton h1_ne
  have h_im_deg : h1.degree (imageUnder πMat W.1) = -Real.log w := by
    rw [hπ_image, metric_degree_span_singleton h1 h1_ne]
    have hnorm1 : ∀ σ : Place F ℂ, h1.normAt σ ![(1 : F)] = w := by
      intro σ
      have hsq : h1.squaredNormAt σ ![(1 : F)] = w ^ 2 := by
        change (recoveryWeightMetric ![wh] _).squaredNormAt σ ![(1 : F)] = w ^ 2
        rw [recoveryWeightMetric_squaredNormAt, Fin.sum_univ_one]
        simp [hwSq]
      rw [← Real.sqrt_sq hw.le, ← hsq]
      rfl
    simp only [hnorm1, mean_const]
  have h_rk_W : QL.moduleRank D + 1 = QL.moduleRank W.1 := by
    have hrk : QL.moduleRank (imageUnder πMat W.1) + QL.moduleRank D = QL.moduleRank W.1 :=
      h_images.1
    rw [h_im_rk] at hrk
    omega
  have h_deg_sub : X.metric.degree W.1 - X.metric.degree D ≤ -Real.log w := by
    have hdeg : X.metric.degree W.1 - X.metric.degree D ≤
        h1.degree (imageUnder πMat W.1) +
          (QL.moduleRank (imageUnder πMat W.1) : ℝ) * mean fun _ : Place F ℂ => Real.log 1 :=
      h_images.2
    rw [h_im_deg, Real.log_one, mean_const, mul_zero, add_zero] at hdeg
    exact hdeg
  -- Lower bound on deg W from W = X.ge t
  have h_deg_W : t * (QL.moduleRank W.1 : ℝ) ≤ X.metric.degree W.1 := by
    have hmin_ge : (t : EReal) ≤ X.degree.muMinOn ⊥ W := X.degree.le_muMinOn_ge t
    have hmin_le : X.degree.muMinOn ⊥ W ≤ (X.degree.slope ⊥ W : EReal) :=
      X.degree.muMinOn_le_slope bot_le (bot_lt_iff_ne_bot.2 hW_ne_bot)
    have hslope : t ≤ X.degree.slope ⊥ W := EReal.coe_le_coe_iff.1 (hmin_ge.trans hmin_le)
    rw [X.degree_slope_bot W, Metric.submoduleSlope] at hslope
    have hrk_pos : (0 : ℝ) < (QL.moduleRank W.1 : ℝ) := by
      have : 0 < QL.moduleRank W.1 := by omega
      exact Nat.cast_pos.2 this
    exact (le_div_iff₀ hrk_pos).1 hslope
  -- Show D = ⊥ by contradiction with `sep`
  have hD_rk_zero : QL.moduleRank D = 0 := by
    by_contra hD_ne_zero
    have hs_pos : 0 < QL.moduleRank D := Nat.pos_of_ne_zero hD_ne_zero
    have hs_ge_one : (1 : ℝ) ≤ (QL.moduleRank D : ℝ) := by exact_mod_cast hs_pos
    have hs_pos_R : (0 : ℝ) < (QL.moduleRank D : ℝ) := by exact_mod_cast hs_pos
    -- Slope lower bound on D
    have hD_deg : -((QL.moduleRank D : ℝ) * Real.log a) - Real.log (a / w) ≤ X.metric.degree D := by
      have h1' : ((QL.moduleRank D : ℝ) + 1) * (-Real.log a) ≤ X.metric.degree W.1 := by
        have hrk_R : (QL.moduleRank W.1 : ℝ) = (QL.moduleRank D : ℝ) + 1 := by exact_mod_cast h_rk_W.symm
        rw [← ht_eq, ← hrk_R, mul_comm]
        exact h_deg_W
      have hlog_div : Real.log (a / w) = Real.log a - Real.log w :=
        Real.log_div (Real.exp_pos _).ne' hw.ne'
      linarith
    have hD_slope : -Real.log (a ^ 2 / w) ≤ X.metric.submoduleSlope D := by
      rw [Metric.submoduleSlope, le_div_iff₀ hs_pos_R]
      have hlog_nonneg : 0 ≤ Real.log (a / w) :=
        Real.log_nonneg ((one_le_div hw).2 ha_ge_w)
      have hlog_sq : Real.log (a ^ 2 / w) = Real.log a + Real.log (a / w) := by
        have hpos_a : 0 < a := Real.exp_pos _
        rw [Real.log_div (pow_pos hpos_a 2).ne' hw.ne', Real.log_pow,
          Real.log_div hpos_a.ne' hw.ne']
        push_cast
        ring
      have hmul : Real.log (a / w) ≤ Real.log (a / w) * (QL.moduleRank D : ℝ) :=
        le_mul_of_one_le_right hlog_nonneg hs_ge_one
      rw [hlog_sq]
      linarith
    -- Drop coordinate 1 to map D isometrically into Λ
    let dropMat : Matrix (Fin 2) (Fin 3) F :=
      Matrix.of fun i j => if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 2) then 1 else 0
    have hdrop_mulVec : ∀ x : Fin 3 → F, dropMat *ᵥ x = ![x 0, x 2] := by
      intro x
      ext i
      fin_cases i <;> simp [dropMat, Matrix.mulVec, dotProduct]
    have hD_coord1 : ∀ x ∈ D, x 1 = 0 := by
      intro x hx
      have hker : πMat *ᵥ x = 0 := hx.2
      have h0 := congrFun (hπ_mulVec x ▸ hker) 0
      simpa using h0
    have hD_le_X : D ≤ X.carrierModule := fun x hx => W.2.le hx.1
    have hdrop_mem : imageUnder dropMat D ≤ Λ.carrierModule := by
      rintro y ⟨x, hxD, rfl⟩
      obtain ⟨z, hz, hz_eq⟩ := hX_int x (hD_le_X hxD)
      have hz1 : z (.inl 1) = 0 := by
        have hx1 : x 1 = 0 := hD_coord1 x hxD
        have h1' := congrFun hz_eq 1
        have hval : (z (.inl 1) : F) = 0 := h1'.trans hx1
        exact Subtype.ext hval
      let z' : Fin 1 ⊕ Fin 1 → 𝓞 F := Sum.elim ![z (.inl 0)] ![z (.inr 0)]
      have hz' : z' ∈ primePublicCarrier (fun (_ : Fin 1) (_ : Fin 1) => A) := by
        refine mem_primePublicCarrier.mpr ?_
        have hz'0 := mem_primePublicCarrier.mp hz
        ext i
        fin_cases i
        have h0 := congrFun hz'0 0
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          Matrix.cons_val_zero, Matrix.cons_val_one, hz1, map_zero, mul_zero,
          add_zero] at h0
        simpa [z', Matrix.mulVec, dotProduct, Fin.sum_univ_one] using h0
      refine ⟨z', hz', ?_⟩
      change recoveryGraphEmbedding (finSumFinEquiv (m := 1) (n := 1)).symm z' = dropMat *ᵥ x
      rw [hdrop_mulVec]
      ext i
      fin_cases i
      · exact congrFun hz_eq 0
      · exact congrFun hz_eq 2
    have hdrop_isom : ∀ σ : Place F ℂ, ∀ x ∈ D,
        Λ.metric.squaredNormAt σ (dropMat *ᵥ x) = X.metric.squaredNormAt σ x := by
      intro σ x hxD
      rw [hdrop_mulVec]
      change (recoveryWeightMetric publicWeight publicPos).squaredNormAt σ ![x 0, x 2] =
        (recoveryWeightMetric augmentedWeight augmentedPos).squaredNormAt σ x
      rw [recoveryWeightMetric_squaredNormAt, recoveryWeightMetric_squaredNormAt,
        Fin.sum_univ_two, Fin.sum_univ_three]
      simp [publicWeight, augmentedWeight, hD_coord1 x hxD]
    have hdrop_inj : ∀ x ∈ D, dropMat *ᵥ x = 0 → x = 0 := by
      intro x hxD h0
      rw [hdrop_mulVec] at h0
      ext i
      fin_cases i
      · exact congrFun h0 0
      · exact hD_coord1 x hxD
      · exact congrFun h0 1
    have hD_fg : D.FG := X.fg_of_le hD_le_X
    have hdrop_deg : Λ.metric.degree (imageUnder dropMat D) = X.metric.degree D :=
      X.metric.deg_imageUnder_of_isometry hD_fg Λ.metric hdrop_isom
    have hdrop_rk : QL.moduleRank (imageUnder dropMat D) = QL.moduleRank D :=
      rk_imageUnder hdrop_inj
    have hdrop_slope : Λ.metric.submoduleSlope (imageUnder dropMat D) = X.metric.submoduleSlope D := by
      rw [Metric.submoduleSlope, Metric.submoduleSlope, hdrop_deg, hdrop_rk]
    have hdrop_ne_bot : imageUnder dropMat D ≠ ⊥ := by
      intro hbot
      have : QL.moduleRank (imageUnder dropMat D) = 0 := by rw [hbot]; exact moduleRank_bot
      rw [hdrop_rk] at this
      exact hD_ne_zero this
    have hΛ_rk_pos : 0 < Λ.rank := by
      have hfull : Λ.Full := recoveryGraphLattice_full _ _ _ hq
      change 0 < finrank F Λ.span
      rw [hfull.1, finrank_top, Module.finrank_fin_fun]
      decide
    have hdet_le : recoveryDeterminant Λ ≤ a ^ 2 / w := by
      calc recoveryDeterminant Λ
          ≤ Real.exp (-Λ.metric.submoduleSlope (imageUnder dropMat D)) :=
            recoveryDeterminant_le Λ _ hdrop_mem hdrop_ne_bot hΛ_rk_pos
        _ = Real.exp (-X.metric.submoduleSlope D) := by rw [hdrop_slope]
        _ ≤ Real.exp (Real.log (a ^ 2 / w)) :=
            Real.exp_le_exp.mpr (by linarith)
        _ = a ^ 2 / w := Real.exp_log (div_pos (pow_pos (Real.exp_pos _) 2) hw)
    linarith
  -- Hence moduleRank W.1 = 1 = moduleRank L, so W = Lsat
  have hW_rk : QL.moduleRank W.1 = 1 := by omega
  have hW_eq_Lsat : W = Lsat :=
    (HermitianLattice.Saturated.eq_of_le_of_rk_le hLsat_le_W (by rw [hW_rk, hL_rk])).symm
  -- W = X.ge t is a canonical term of rank 1, hence W = X.degree.term 1
  have hW_isTerm : X.degree.IsTerm W := by
    rw [Degree.isTerm_iff_lt]
    exact (X.degree.muMaxOn_ge_lt t).trans_le (X.degree.le_muMinOn_ge t)
  obtain ⟨i, hi_le, hW_term_i⟩ := X.degree.isTerm_iff.1 hW_isTerm
  have hi_eq_one : i = 1 := by
    have hi_ne_zero : i ≠ 0 := by
      intro hi0
      rw [hi0, Degree.term_zero] at hW_term_i
      exact hW_ne_bot hW_term_i
    have hi_le_one : i ≤ 1 := by
      by_contra hi_gt
      have h1_lt : (1 : ℕ) < i := by omega
      have hlt01 : X.degree.term 0 < X.degree.term 1 :=
        X.degree.term_lt_term Nat.zero_lt_one (by omega)
      have hlt1i : X.degree.term 1 < X.degree.term i :=
        X.degree.term_lt_term h1_lt hi_le
      have hrk01 : 0 < X.degree.rk (X.degree.term 1) := by
        simpa [Degree.term_zero, X.degree.rk_bot] using X.degree.rk_strictMono hlt01
      have hrk1i : X.degree.rk (X.degree.term 1) < X.degree.rk W := by
        rw [hW_term_i]
        exact X.degree.rk_strictMono hlt1i
      change X.degree.rk (X.degree.term 1) < QL.moduleRank W.1 at hrk1i
      omega
    omega
  have hterm1_eq : X.degree.term 1 = Lsat := by
    subst hi_eq_one
    exact hW_term_i.symm.trans hW_eq_Lsat
  refine ⟨congrArg Subtype.val hterm1_eq, ?_, ?_⟩
  · rw [congrArg Subtype.val hterm1_eq]
    exact Submodule.subset_span (Set.mem_singleton zStar)
  · intro y hy hy1
    rw [congrArg Subtype.val hterm1_eq] at hy
    rw [Submodule.mem_span_singleton] at hy
    obtain ⟨c, rfl⟩ := hy
    have hc1 : (c : F) = 1 := by
      simpa [zStar, Algebra.smul_def] using hy1
    have hc : c = 1 := Subtype.ext hc1
    simp [hc]

end ScalarModuleIsolation

section ErrorBox

/-- An algebraic integer lies in the coordinate box of radius `H` with respect to an integral
basis `β` when every basis coordinate has absolute value at most `H`. -/
def InErrorBox {F : Type} [Field F] [NumberField F] {n : ℕ}
    (β : Basis (Fin n) ℤ (𝓞 F)) (H : ℕ) (x : 𝓞 F) : Prop :=
  ∀ j : Fin n, |(β.repr x j : ℤ)| ≤ H

/-- Complex-embedding formulation of `cyclotomic_subfield_small_integerBasis`. -/
theorem cyclotomic_subfield_small_integerBasis_complex {m : ℕ} [NeZero m]
    {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {m} ℚ K]
    {ζ : K} (root : IsPrimitiveRoot ζ m) (F : IntermediateField ℚ K) :
    ∃ β : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F),
      ∀ i (σ : F →+* ℂ), ‖σ (β i : F)‖ ≤ m := by
  obtain ⟨β, hβ⟩ := cyclotomic_subfield_small_integerBasis root F
  refine ⟨β, fun i σ => ?_⟩
  exact hβ i (InfinitePlace.mk σ)

/-- Every element in the error box `InErrorBox β H` has all complex embeddings bounded by
`n * B * H`, where `B` bounds the complex embeddings of the basis `β`. -/
theorem inErrorBox_embedding_norm_le {F : Type} [Field F] [NumberField F] {n : ℕ}
    {β : Basis (Fin n) ℤ (𝓞 F)} {B : ℝ} {H : ℕ} {x : 𝓞 F}
    (_hB : 0 ≤ B)
    (hβ : ∀ i (σ : F →+* ℂ), ‖σ (β i : F)‖ ≤ B)
    (hx : InErrorBox β H x) :
    ∀ σ : F →+* ℂ, ‖σ (x : F)‖ ≤ (n : ℝ) * B * H := by
  intro σ
  have hsum : (x : F) = ∑ j : Fin n, ((β.repr x j : ℤ) : F) * (β j : F) := by
    have hx_eq : x = ∑ j : Fin n, β.repr x j • β j := (β.sum_repr x).symm
    conv_lhs => rw [hx_eq]
    change algebraMap (𝓞 F) F (∑ j : Fin n, β.repr x j • β j) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_zsmul, zsmul_eq_mul]
  rw [hsum, map_sum]
  calc ‖∑ j : Fin n, σ (((β.repr x j : ℤ) : F) * (β j : F))‖
      ≤ ∑ j : Fin n, ‖σ (((β.repr x j : ℤ) : F) * (β j : F))‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin n, (H : ℝ) * B := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [map_mul, map_intCast, norm_mul, Complex.norm_intCast]
        have hj : |(β.repr x j : ℝ)| ≤ (H : ℝ) := by exact_mod_cast hx j
        exact mul_le_mul hj (hβ j σ) (norm_nonneg _) (Nat.cast_nonneg H)
    _ = (n : ℝ) * B * H := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- Section 2.1 error-box line-volume bound: when the complex embeddings of `v` and `e` are
bounded by `n * M_bd * H` and `2 * (n * M_bd * H)^2 ≤ w^2`, the planted scalar line has
`a^2 ≤ 2 * w^2` and `a^2 / w ≤ 2 * w`. -/
theorem scalarLine_plantedRatio_le {F : Type} [Field F] [NumberField F]
    {M_bd w : ℝ} {H : ℕ} {wh : ℚ} {v e : 𝓞 F}
    (hw : 0 < w) (hh : 0 < wh) (hwSq : (wh : ℝ) = w ^ 2)
    (hbound : 2 * ((finrank ℚ F : ℝ) * M_bd * H) ^ 2 ≤ w ^ 2)
    (hve : ∀ σ : F →+* ℂ,
      ‖σ (v : F)‖ ≤ (finrank ℚ F : ℝ) * M_bd * H ∧
      ‖σ (e : F)‖ ≤ (finrank ℚ F : ℝ) * M_bd * H) :
    let augmentedWeight : Fin 3 → ℚ := ![1, wh, 1]
    let augmentedPos : ∀ i, 0 < augmentedWeight i := fun i => by
      fin_cases i <;> [exact zero_lt_one; exact hh; exact zero_lt_one]
    let h := recoveryWeightMetric augmentedWeight augmentedPos
    let zStar : Fin 3 → F := ![(v : F), 1, (e : F)]
    let a := Real.exp (-h.submoduleSlope (Submodule.span (𝓞 F) {zStar}))
    a ^ 2 ≤ 2 * w ^ 2 ∧ a ^ 2 / w ≤ 2 * w := by
  intro augmentedWeight augmentedPos h zStar a
  have hzStar_ne : zStar ≠ 0 := by
    intro h0
    have h1 := congrFun h0 1
    simp [zStar] at h1
  have hsq_le : ∀ σ : Place F ℂ, h.squaredNormAt σ zStar ≤ 2 * w ^ 2 := by
    intro σ
    rw [recoveryWeightMetric_squaredNormAt, Fin.sum_univ_three]
    simp only [augmentedWeight, zStar, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Rat.cast_one, one_mul, map_one,
      norm_one, one_pow, mul_one, hwSq]
    have hv_sq : ‖σ (v : F)‖ ^ 2 ≤ ((finrank ℚ F : ℝ) * M_bd * H) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hve σ).1 2
    have he_sq : ‖σ (e : F)‖ ^ 2 ≤ ((finrank ℚ F : ℝ) * M_bd * H) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hve σ).2 2
    linarith
  have hlog_le : -h.submoduleSlope (Submodule.span (𝓞 F) {zStar}) ≤ Real.log (2 * w ^ 2) / 2 := by
    rw [metric_submoduleSlope_span_singleton h hzStar_ne, neg_neg]
    calc (mean fun σ : Place F ℂ => Real.log (h.normAt σ zStar))
        ≤ mean fun _ : Place F ℂ => Real.log (2 * w ^ 2) / 2 := by
          refine mean_le_mean fun σ => ?_
          have hpos_sq : 0 < h.squaredNormAt σ zStar := h.squaredNormAt_pos σ hzStar_ne
          have hnorm_log : Real.log (h.normAt σ zStar) = Real.log (h.squaredNormAt σ zStar) / 2 := by
            rw [← h.normAt_sq σ zStar, Real.log_pow]
            ring
          rw [hnorm_log]
          exact div_le_div_of_nonneg_right (Real.log_le_log hpos_sq (hsq_le σ)) (by norm_num)
      _ = Real.log (2 * w ^ 2) / 2 := mean_const _
  have ha_sq : a ^ 2 ≤ 2 * w ^ 2 := by
    have hexp : a ^ 2 = Real.exp (2 * (-h.submoduleSlope (Submodule.span (𝓞 F) {zStar}))) := by
      simp only [a, ← Real.exp_nat_mul]
      norm_num
    rw [hexp]
    calc Real.exp (2 * (-h.submoduleSlope (Submodule.span (𝓞 F) {zStar})))
        ≤ Real.exp (Real.log (2 * w ^ 2)) := Real.exp_le_exp.mpr (by linarith)
      _ = 2 * w ^ 2 := Real.exp_log (by positivity)
  refine ⟨ha_sq, ?_⟩
  calc a ^ 2 / w ≤ (2 * w ^ 2) / w := div_le_div_of_nonneg_right ha_sq hw.le
    _ = 2 * w := by field_simp

end ErrorBox

end PrimeFiltration
