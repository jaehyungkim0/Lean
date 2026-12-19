import PrimeFiltration.TablePlaneAccept

namespace SubexponentialFiltration

open PrimeFiltration QL QL.P01 QL.RankTwo Matrix Module NumberField OneField
open scoped MatrixOrder

/-- The aspect ratio and the exponential of twice the cutoff are independent
dyadic parameters. This covers both scheduler calls and internal shear calls. -/
def ValidShear {n : ℕ} (w : WrittenShearQuery n) : Prop :=
  IsPow2 w.1 ∧ IsPow2 w.2.2 ∧ 1 ≤ w.2.2

noncomputable def decodeShear {n : ℕ} {E : Type} [Field E] [NumberField E]
    (θ : Basis (Fin n) ℚ E) (w : WrittenShearQuery n) (h : ValidShear w) : Query E :=
  ⟨w.1, θ.equivFun.symm w.2.1, w.2.2, h.1, h.2.1, h.2.2⟩

/- These decoding proofs specialize the same exact tests as
PrimeFiltration.TableWrittenPlane and PrimeFiltration.TablePlaneAccept.
The tests themselves and their polynomial machine implementations are reused. -/

theorem decodeShear_freePlane {n : ℕ}
    {K : Type} [Field K] [NumberField K] {E : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ E}
    {T : Fin n → Fin n → Fin n → ℚ} (hT : IsMultiplicationTable θ T)
    (B : Basis (Fin n) ℤ (𝓞 E)) (hB : ∀ i, (B i : E) = θ i)
    (one : Fin n → ℚ) (hOne : θ.equivFun.symm one = 1)
    (w : WrittenShearQuery n) (hw : ValidShear w) :
    let q := decodeShear θ w hw
    IsEncodingOf θ (tableWrittenFreePlane T one w) q.lat := by
  intro q
  let x := tableWrittenFreePlane T one w
  have id (i : Fin 2) (j : Fin n) : idealVector θ x i j = θ j := by
    apply θ.equivFun.injective
    simp only [idealVector, LinearEquiv.apply_symm_apply, x, tableWrittenFreePlane, Basis.equivFun_apply]
    funext k
    simp only [Nat.cast_one, div_one, Basis.repr_self, Finsupp.single_apply, Matrix.one_apply]
    by_cases e : j = k <;> simp [e]
  refine ⟨fun i => ⟨isHNF_one, ⟨⟨le_rfl, fun j => ?_⟩, fun d h => h.1⟩⟩, fun y => ?_, ?_⟩
  · change IsIntegral ℤ (((1 : ℕ) : E) * idealVector θ x i j)
    simpa only [Nat.cast_one, one_mul, id, ← hB] using (show IsIntegral ℤ (B j : E) from (B j).2)
  · change y ∈ (plane q.r_pos q.t).carrierModule ↔
      ∀ i, y i ∈ Submodule.span ℤ (Set.range (idealVector θ x i))
    rw [mem_plane q.r_pos q.t]
    refine forall_congr' fun i => ?_
    rw [show idealVector θ x i = θ from funext (id i)]
    constructor
    · intro int
      let j : 𝓞 E := ⟨y i, int⟩
      apply (Submodule.mem_span_range_iff_exists_fun ℤ).mpr
      refine ⟨fun k => B.repr j k, ?_⟩
      have eq := congrArg (fun b : 𝓞 E => (b : E)) (B.sum_repr j)
      simpa only [map_sum, map_zsmul, hB, show (j : E) = y i from rfl] using eq
    · intro mem
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp mem
      rw [← hc]
      exact IsIntegral.sum _ fun j _ => by rw [← hB]; exact (B j).2.zsmul (c j)
  · dsimp only [x, tableWrittenFreePlane]
    rw [tableWrittenPlaneGram_eq hT one hOne]
    exact plane_over q.r_pos q.t

set_option maxHeartbeats 1500000 in
theorem planeFormAccept_iff {n : ℕ}
    {K : Type} [Field K] [NumberField K] {E : IntermediateField ℚ K} [IsTotallyReal E]
    {θ : Basis (Fin n) ℚ E} {T : Fin n → Fin n → Fin n → ℚ}
    (hT : IsMultiplicationTable θ T) (one : Fin n → ℚ) (hOne : θ.equivFun.symm one = 1)
    (B₀ : Basis (Fin n) ℤ (𝓞 E)) (hB₀ : ∀ i, (B₀ i : E) = θ i)
    (a₀ : ℚ) (w : WrittenShearQuery n) (hw : ValidShear w)
    (H : Matrix (Fin 2) (Fin 2) (Fin n → ℚ)) :
    tablePlaneFormAccept T one a₀ w H ↔
      (decodeShear θ w hw).IsForm a₀ (H.map θ.equivFun.symm) := by
  let q := decodeShear θ w hw
  let B := tableWrittenPlaneGram T one w.1 w.2.1
  let Φ := H.map θ.equivFun.symm
  have gram : B.map θ.equivFun.symm = q.gram := tableWrittenPlaneGram_eq hT one hOne w.1 w.2.1
  have leTest (X Y : Matrix (Fin 2) (Fin 2) (Fin n → ℚ)) :
      (periodTraceGram T (Y-X)).PosSemidef ↔
        TotLe (X.map θ.equivFun.symm) (Y.map θ.equivFun.symm) := by
    refine (periodTraceGram_psd_of_table hT (Y-X)).trans ?_
    unfold TotLe
    apply forall_congr'
    intro v
    rw [Matrix.le_iff]
    have maps : ((Y-X).map θ.equivFun.symm).map v =
        (Y.map θ.equivFun.symm).map v - (X.map θ.equivFun.symm).map v := by
      apply Matrix.ext
      intro i j
      simp only [Matrix.sub_apply, Matrix.map_apply, map_sub]
    rw [maps]
  have scale (c : ℚ) : (c • B).map θ.equivFun.symm = (c : E) • q.gram := by
    apply Matrix.ext
    intro i j
    change θ.equivFun.symm (c • B i j) = (c : E) * q.gram i j
    rw [map_smul, Rat.smul_def]
    exact congrArg _ (congrFun₂ gram i j)
  change (∀ i j k, (H i j k).den = 1) ∧ _ ∧ _ ↔ q.IsForm a₀ Φ
  rw [leTest, leTest, scale, scale]
  constructor
  · rintro ⟨ints, low, high⟩
    refine ⟨HermitianLattice.isIntegralForm_iff.2 ⟨?_, (planeFormIntegral_iff q Φ).2 fun i j =>
      (primePowerCoordinateDenominators_eq_one B₀ hB₀ (H i j)).1 (ints i j)⟩, low, high⟩
    intro v
    have lowAt := (smul_totLe_iff.1 low) v
    rw [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] at lowAt
    exact (((totPos_gram q.r_pos q.t) v).smul (by norm_num : (0 : ℝ) < 1/3)).of_le lowAt
  · intro h
    refine ⟨fun i j => (primePowerCoordinateDenominators_eq_one B₀ hB₀ (H i j)).2
      ((planeFormIntegral_iff q Φ).1 h.integral.val i j), h.lower, h.upper⟩

private theorem tablePlaneLineNorm_eq {n : ℕ} {E : Type} [Field E] [NumberField E]
    {θ : Basis (Fin n) ℚ E} {T : Fin n → Fin n → Fin n → ℚ}
    (hT : IsMultiplicationTable θ T)
    (one : Fin n → ℚ) (hOne : θ.equivFun.symm one = 1)
    (q : WrittenShearQuery n) (z : Fin n → ℚ) :
    let v := ![θ.equivFun.symm z, (1 : E)]
    θ.equivFun.symm (tablePlaneLineNorm T one q z) =
      v ⬝ᵥ gram q.1 (θ.equivFun.symm q.2.1) *ᵥ v := by
  intro v
  rw [dot_gram]
  unfold tablePlaneLineNorm
  rw [map_add, map_smul, map_smul, Rat.smul_def, Rat.smul_def, decode_periodProduct_of_table hT,
    hOne, map_sub, mul_one, Rat.cast_inv]
  simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one, one_div]

set_option maxHeartbeats 1800000 in
/-- The exact rational test accepts precisely the valid lines of the
written plane. -/
theorem planeLineAccept_iff {n : ℕ}
    {K : Type} [Field K] [NumberField K] {E : IntermediateField ℚ K} [IsTotallyReal E]
    {θ : Basis (Fin n) ℚ E} {T : Fin n → Fin n → Fin n → ℚ}
    (hT : IsMultiplicationTable θ T)
    (one : Fin n → ℚ) (hOne : θ.equivFun.symm one = 1)
    (B : Basis (Fin n) ℤ (𝓞 E)) (hB : ∀ i, (B i : E) = θ i)
    (w : WrittenShearQuery n) (hw : ValidShear w) (z : Fin n → ℚ) :
    let S := Submodule.span E {![θ.equivFun.symm z, (1 : E)]}
    tablePlaneLineAccept T one w z ↔
      (decodeShear θ w hw).IsLine S := by
  intro S
  let q := decodeShear θ w hw
  let y : Fin 2 → E := ![θ.equivFun.symm z, (1 : E)]
  let Y := q.lat.intersection S
  let X := writtenPlaneLineCoefficients T z
  let C := Matrix.of (rankBasis n X)
  let m := (periodRegular T (tablePlaneLineNorm T one w z)).det
  have ynz : y ≠ 0 := fun h => one_ne_zero (congrFun h 1)
  have span : Submodule.span E (Y : Set (Fin 2 → E)) = S := q.lat.span_saturatedCut S
  have rk : finrank E S = 1 := finrank_span_singleton ynz
  have ymem : y ∈ Submodule.span E (Y : Set (Fin 2 → E)) := by
    rw [span]
    exact Submodule.mem_span_singleton_self y
  have fgY : Y.FG := q.lat.fg_of_le (q.lat.intersection_le S)
  obtain ⟨I, hI, Yeq⟩ := exists_eq_idealLine fgY (q.lat.rk_saturatedCut S |>.trans rk) ymem ynz
  have memX (a : Fin n → ℚ) : a ∈ X ↔ θ.equivFun.symm a ∈ I := by
    let c := θ.equivFun.symm a
    have memI : c ∈ I ↔ c • y ∈ Y := by
      rw [Yeq]
      refine ⟨fun h => smul_mem_idealLine h _, ?_⟩
      rintro ⟨c',hc',hc⟩
      have same : c' = c := by
        have h := congrFun hc 1
        simpa [y] using h
      exact same ▸ hc'
    rw [memI]
    change a ∈ X ↔ c • y ∈ q.lat.intersection S
    rw [HermitianLattice.mem_intersection]
    have free := mem_plane q.r_pos q.t (z := c • y)
    change c • y ∈ q.lat.carrierModule ↔ _ at free
    rw [free]
    have inS : c • y ∈ S := Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    rw [and_iff_left inS, Fin.forall_fin_two]
    change a ∈ periodIntegerGroup n ∧ periodProduct T z a ∈ periodIntegerGroup n ↔
      IsIntegral ℤ (c * θ.equivFun.symm z) ∧ IsIntegral ℤ (c * 1)
    rw [periodIntegerGroup_mem, periodIntegerGroup_mem, primePowerCoordinateDenominators_eq_one B hB,
      primePowerCoordinateDenominators_eq_one B hB, decode_periodProduct_of_table hT, mul_one, mul_comm (θ.equivFun.symm z)]
    exact and_comm
  have Xeq : X.map (θ.equivFun.symm.restrictScalars ℤ).toLinearMap = NumberFields.grp I := by
    ext x
    refine ⟨?_, ?_⟩
    · rintro ⟨a,ha,rfl⟩
      exact (memX a).1 ha
    · intro h
      refine ⟨θ.equivFun x, (memX _).2 ?_, θ.equivFun.symm_apply_apply x⟩
      rwa [θ.equivFun.symm_apply_apply]
  have normC : |C.det| = FractionalIdeal.absNorm I :=
    primePowerGroupDet_absNorm B hB X ((Submodule.fg_span (Set.finite_range _)).inf_left) hI Xeq
  have normM : m = Algebra.norm ℚ (y ⬝ᵥ q.gram *ᵥ y) := by
    change (periodRegular T (tablePlaneLineNorm T one w z)).det = _
    rw [periodRegular_eq_of_table hT, ← Algebra.norm_eq_matrix_det θ]
    exact congrArg (Algebra.norm ℚ) (tablePlaneLineNorm_eq hT one hOne w z)
  have detCalc (G : Matrix (Fin 2) (Fin 2) E) :
      (gramOn G.bilin (fun _ : Unit => y)).det = y ⬝ᵥ G *ᵥ y := by
    rw [det_unique]
    rfl
  have expDegree : Real.exp (-(2*(n : ℝ)*q.lat.metric.degree Y)) = ((C.det^2*m : ℚ) : ℝ) := by
    have expEq : Real.exp (-(2*(finrank ℚ E : ℝ)*q.lat.metric.degree Y)) =
        normDet q.gram (fun _ : Unit => I) (fun _ : Unit => y) :=
      (plane_over q.r_pos q.t).exp_deg_eq (Yeq ▸ isPseudoBasis_idealLine hI ynz)
    have dim : finrank ℚ E = n := by simpa using finrank_eq_card_basis θ
    rw [dim] at expEq
    have prod : (∏ _ : Unit, I) = I := by simp
    rw [expEq, normDet, prod, detCalc, ← normM, ← normC, sq_abs]
  have compare : C.det^2*m*q.x^n < 1 ↔ q.kappa < q.lat.metric.degree Y := by
    rw [← Rat.cast_lt (K := ℝ)]
    rw [Rat.cast_mul, Rat.cast_pow, Rat.cast_one, ← expDegree]
    have qpos : (0 : ℝ) < q.x := by exact_mod_cast (zero_lt_one.trans_le q.one_le_x)
    have expX : (q.x : ℝ)^n = Real.exp ((n : ℝ)*Real.log q.x) := by
      rw [Real.exp_nat_mul, Real.exp_log qpos]
    rw [expX, ← Real.exp_add, ← Real.exp_zero, Real.exp_lt_exp]
    have pos : (0 : ℝ) < 2*(n : ℝ) := by
      have dim : finrank ℚ E = n := by simpa using finrank_eq_card_basis θ
      rw [← dim]
      exact mul_pos two_pos (Nat.cast_pos.2 finrank_pos)
    have eq : -(2*(n : ℝ)*q.lat.metric.degree Y) + (n : ℝ)*Real.log q.x =
        (2*(n : ℝ))*(q.kappa - q.lat.metric.degree Y) := by unfold Query.kappa; ring
    rw [eq, ← sub_neg (a := q.kappa) (b := q.lat.metric.degree Y)]
    constructor
    · intro h
      by_contra! h'
      exact h.not_ge (mul_nonneg pos.le h')
    · intro h
      exact mul_neg_of_pos_of_neg pos h
  change C.det^2*m*q.x^n < 1 ↔ q.IsLine S
  exact compare.trans ⟨fun h => ⟨rk,h⟩, fun h => h.lt_deg⟩

end SubexponentialFiltration
