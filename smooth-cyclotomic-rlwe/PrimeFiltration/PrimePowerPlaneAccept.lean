import PrimeFiltration.PrimePowerWrittenPlane
import PrimeFiltration.PrimePowerIdealArithmetic
import PrimeFiltration.PeriodImprovementPlaneLineSpec

namespace PrimeFiltration

open QL QL.RankTwo Matrix Module NumberField OneField
open scoped MatrixOrder

/-- Check the integral form reply by two rational PSD tests and coordinate
integrality in the presented number field. -/
def primePowerPlaneFormAccept {n : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (a₀ : ℚ) (q : WrittenShearQuery n) (H : Matrix (Fin 2) (Fin 2) (Fin n → ℚ)) : Prop :=
  let G := primePowerWrittenPlaneGram T q.1 q.2.1
  (∀ i j k, (H i j k).den = 1) ∧
    (periodTraceGram T (H - (1/3 : ℚ) • G)).PosSemidef ∧
    (periodTraceGram T ((a₀ * q.2.2) • G - H)).PosSemidef

theorem primePowerPlaneFormAccept_poly {Γ : Ctx} {n : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {a₀ : Γ.ι → ℚ} {q : ∀ i, WrittenShearQuery (n i)}
    {H : ∀ i, Matrix (Fin 2) (Fin 2) (Fin (n i) → ℚ)}
    (hn : PolyU Γ n) (hT : Poly Γ T) (ha : Poly Γ a₀) (hq : Poly Γ q) (hH : Poly Γ H) :
    Poly Γ fun i => primePowerPlaneFormAccept (T i) (a₀ i) (q i) (H i) := by
  classical
  let two : PolyU Γ fun _ => 2 := Poly.un_const 2
  let e := PolyEnum.fin two
  let en := PolyEnum.fin hn
  have G := primePowerWrittenPlaneGram_poly hn hT hq.fst hq.snd.fst
  have integral : Poly Γ fun i => ∀ a b k, (H i a b k).den = 1 := by
    apply Poly.forall_enum e
    apply Poly.forall_enum e.weaken
    apply Poly.forall_enum en.weaken.weaken
    exact (((hH.weaken.weaken.weaken.app Poly.var.weaken.weaken).app Poly.var.weaken).app Poly.var).rat_den.eq
      (Poly.const 1)
  have lo := periodRationalFormScale_poly hn two G (Poly.const (1/3 : ℚ))
  have hi := periodRationalFormScale_poly hn two G (ha.rat_mul hq.snd.snd)
  have sub {X Y : ∀ i, Matrix (Fin 2) (Fin 2) (Fin (n i) → ℚ)}
      (hX : Poly Γ X) (hY : Poly Γ Y) : Poly Γ fun i => X i-Y i := by
    apply Poly.lam e
    apply Poly.lam e.weaken
    apply Poly.lam en.weaken.weaken
    simp only [Matrix.sub_apply, Pi.sub_apply]
    poly
  exact integral.and' ((periodTraceGram_poly hT (sub hH lo)).posSemidef.and'
    (periodTraceGram_poly hT (sub hi hH)).posSemidef)

/-- Integral coordinates are exactly the rationals with unit denominator
when the chosen basis is an integral basis. -/
theorem primePowerCoordinateDenominators_eq_one {n : ℕ} {E : Type} [Field E] [NumberField E]
    {θ : Basis (Fin n) ℚ E} (B : Basis (Fin n) ℤ (𝓞 E)) (hB : ∀ i, (B i : E) = θ i)
    (x : Fin n → ℚ) : (∀ i, (x i).den = 1) ↔ IsIntegral ℤ (θ.equivFun.symm x) := by
  rw [isIntegral_iff_mem_one, writtenInteger_iff_of_basis B hB]
  refine ⟨fun h => ⟨fun i => (x i).num, fun i => Rat.coe_int_num_of_den_eq_one (h i)⟩, ?_⟩
  rintro ⟨c, h⟩ i
  rw [← h i]
  exact Rat.den_intCast _

set_option maxHeartbeats 1500000 in
theorem primePowerPlaneFormAccept_iff {p a n : ℕ} [Fact p.Prime]
    {K : Type} [Field K] [NumberField K] {E : IntermediateField ℚ K} [IsTotallyReal E]
    {θ : Basis (Fin n) ℚ E} {T : Fin n → Fin n → Fin n → ℚ}
    (hT : IsMultiplicationTable θ T) (D : PrimePowerRealTraceData p a θ)
    (B₀ : Basis (Fin n) ℤ (𝓞 E)) (hB₀ : ∀ i, (B₀ i : E) = θ i)
    (a₀ : ℚ) (Θ : ℕ) (pol : IsPow2 (Θ : ℚ)) (t : Fin n → ℚ)
    (H : Matrix (Fin 2) (Fin 2) (Fin n → ℚ)) :
    primePowerPlaneFormAccept T a₀ (writtenImprovementPlaneQuery Θ t) H ↔
      (writtenImprovementPlaneRead θ Θ pol t).IsForm a₀ (H.map θ.equivFun.symm) := by
  let w := writtenImprovementPlaneQuery Θ t
  let q := writtenImprovementPlaneRead θ Θ pol t
  let B := primePowerWrittenPlaneGram T w.1 w.2.1
  let Φ := H.map θ.equivFun.symm
  have gram : B.map θ.equivFun.symm = q.gram := primePowerWrittenPlaneGram_eq hT D w.1 w.2.1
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

theorem primePowerGroupDet_absNorm {n : ℕ} {E : Type} [Field E] [NumberField E]
    {θ : Basis (Fin n) ℚ E} (B : Basis (Fin n) ℤ (𝓞 E)) (hB : ∀ i, (B i : E) = θ i)
    (X : Submodule ℤ (Fin n → ℚ)) (fg : X.FG) {I : FractionalIdealOf E} (nz : I ≠ 0)
    (eq : X.map (θ.equivFun.symm.restrictScalars ℤ).toLinearMap = NumberFields.grp I) :
    |(Matrix.of (rankBasis n X)).det| = FractionalIdeal.absNorm I := by
  have idealBasis : NumberFields.IsIdealBasis (1 : FractionalIdealOf E) θ := by
    refine NumberFields.isIdealBasis_of_span one_ne_zero θ.linearIndependent ?_
    ext x
    change x ∈ Submodule.span ℤ (Set.range θ) ↔ x ∈ (1 : FractionalIdealOf E)
    rw [Submodule.mem_span_range_iff_exists_fun]
    obtain ⟨z, rfl⟩ := θ.equivFun.symm.surjective x
    rw [writtenInteger_iff_of_basis B hB]
    refine ⟨?_, ?_⟩
    · rintro ⟨c, hc⟩
      refine ⟨c, fun j => ?_⟩
      have e : θ.equivFun.symm (fun i => (c i : ℚ)) = θ.equivFun.symm z := by
        rw [Basis.equivFun_symm_apply]
        simpa only [Int.cast_smul_eq_zsmul] using hc
      exact congrFun (θ.equivFun.symm.injective e) j
    · rintro ⟨c, hc⟩
      refine ⟨c, ?_⟩
      rw [← funext hc, Basis.equivFun_symm_apply]
      simp only [Int.cast_smul_eq_zsmul]

  let read := θ.equivFun.symm
  have dim : finrank ℚ E = n := by simpa using finrank_eq_card_basis θ
  have rank : finrank ℤ X = n := by
    rw [← (read.restrictScalars ℤ).finrank_map_eq X, eq]
    change finrank ℤ I = n
    exact (fractionalIdeal_rank E (Units.mk0 I nz)).trans ((RingOfIntegers.rank E).trans dim)
  let rows := rankBasis n X
  let c := read ∘ rows
  have indep : LinearIndependent ℚ rows :=
    (LinearIndependent.iff_fractionRing ℤ ℚ).1 (linearIndependent_rankBasis fg rank)
  have spans : Submodule.span ℤ (Set.range c) = NumberFields.grp I := by
    change Submodule.span ℤ (Set.range ((read.restrictScalars ℤ).toLinearMap ∘ rows)) = _
    rw [Set.range_comp, ← Submodule.map_span, span_rankBasis fg rank.le, eq]
  have b := NumberFields.isIdealBasis_of_span nz (indep.map' read.toLinearMap
    (LinearMap.ker_eq_bot.2 read.injective)) spans
  rw [b.absNorm_eq (idealBasis), Basis.det_apply]
  have mat : θ.toMatrix c = (Matrix.of rows)ᵀ := by
    apply Matrix.ext
    intro i j
    change θ.repr (read (rows j)) i = rows j i
    exact congrFun (θ.equivFun.apply_symm_apply (rows j)) i
  change |(Matrix.of rows).det| = |(θ.toMatrix c).det|
  rw [mat, Matrix.det_transpose]

/-- The written squared norm of the line vector at the input shear. -/
def primePowerPlaneLineNorm {n : ℕ} (T : Fin n → Fin n → Fin n → ℚ) (q : WrittenShearQuery n)
    (z : Fin n → ℚ) : Fin n → ℚ :=
  q.1 • periodProduct T (z-q.2.1) (z-q.2.1) + q.1⁻¹ • (fun i => (primePowerUnitRow T i : ℚ))

theorem primePowerPlaneLineNorm_poly {Γ : Ctx} {n : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ} {z : ∀ i, Fin (n i) → ℚ}
    {q : ∀ i, WrittenShearQuery (n i)}
    (hn : PolyU Γ n) (hT : Poly Γ T) (hz : Poly Γ z) (hq : Poly Γ q) :
    Poly Γ fun i => primePowerPlaneLineNorm (T i) (q i) (z i) := by
  let en := PolyEnum.fin hn
  have diff : Poly Γ fun i => z i - (q i).2.1 := by
    apply Poly.lam en
    exact (hz.weaken.app Poly.var).rat_sub (hq.snd.fst.weaken.app Poly.var)
  have sq := periodProduct_poly hT diff diff
  apply Poly.lam en
  exact (hq.fst.weaken.rat_mul (sq.weaken.app Poly.var)).rat_add
    ((hq.fst.rat_inv).weaken.rat_mul
      (((primePowerUnitRow_poly hn hT).weaken.app Poly.var).rat_intCast))

/-- Exact rational degree test for the line answer with slope `z`. -/
noncomputable def primePowerPlaneLineAccept {n : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (q : WrittenShearQuery n) (z : Fin n → ℚ) : Prop :=
  let C := Matrix.of (rankBasis n (writtenPlaneLineCoefficients T z))
  let m := (periodRegular T (primePowerPlaneLineNorm T q z)).det
  C.det^2 * m * q.2.2^n < 1

theorem primePowerPlaneLineAccept_poly {Γ : Ctx} {n : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {q : ∀ i, WrittenShearQuery (n i)} {z : ∀ i, Fin (n i) → ℚ}
    (hn : PolyU Γ n) (hT : Poly Γ T) (hq : Poly Γ q) (hz : Poly Γ z) :
    Poly Γ fun i => primePowerPlaneLineAccept (T i) (q i) (z i) := by
  have C := (writtenPlaneLineCoefficients_poly hn hT hz).rankBasis (PolyEnum.fin hn)
  have det := Poly.det (Poly.const (1 : ℚ)) (Poly.matrix_of C)
  have norm := Poly.det (Poly.const (1 : ℚ)) (periodRegular_poly hT (primePowerPlaneLineNorm_poly hn hT hz hq))
  exact (((det.rat_pow (Poly.un_const 2)).rat_mul norm).rat_mul (hq.snd.snd.rat_pow hn)).rat_lt (Poly.const 1)

private theorem primePowerPlaneLineNorm_eq {n : ℕ} {E : Type} [Field E] [NumberField E]
    {θ : Basis (Fin n) ℚ E} {T : Fin n → Fin n → Fin n → ℚ}
    (hT : IsMultiplicationTable θ T)
    (hOne : θ.equivFun.symm (fun i => (primePowerUnitRow T i : ℚ)) = 1)
    (q : WrittenShearQuery n) (z : Fin n → ℚ) :
    let v := ![θ.equivFun.symm z, (1 : E)]
    θ.equivFun.symm (primePowerPlaneLineNorm T q z) =
      v ⬝ᵥ gram q.1 (θ.equivFun.symm q.2.1) *ᵥ v := by
  intro v
  rw [dot_gram]
  unfold primePowerPlaneLineNorm
  rw [map_add, map_smul, map_smul, Rat.smul_def, Rat.smul_def, decode_periodProduct_of_table hT,
    hOne, map_sub, mul_one, Rat.cast_inv]
  simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one, one_div]

set_option maxHeartbeats 1800000 in
/-- The exact rational test accepts precisely the valid lines of the
prime-power plane. -/
theorem primePowerPlaneLineAccept_iff {n : ℕ}
    {K : Type} [Field K] [NumberField K] {E : IntermediateField ℚ K} [IsTotallyReal E]
    {θ : Basis (Fin n) ℚ E} {T : Fin n → Fin n → Fin n → ℚ}
    (hT : IsMultiplicationTable θ T)
    (hOne : θ.equivFun.symm (fun i => (primePowerUnitRow T i : ℚ)) = 1)
    (B : Basis (Fin n) ℤ (𝓞 E)) (hB : ∀ i, (B i : E) = θ i)
    (Θ : ℕ) (pol : IsPow2 (Θ : ℚ)) (t z : Fin n → ℚ) :
    let S := Submodule.span E {![θ.equivFun.symm z, (1 : E)]}
    primePowerPlaneLineAccept T (writtenImprovementPlaneQuery Θ t) z ↔
      (writtenImprovementPlaneRead θ Θ pol t).IsLine S := by
  intro S
  let q := writtenImprovementPlaneRead θ Θ pol t
  let w := writtenImprovementPlaneQuery Θ t
  let y : Fin 2 → E := ![θ.equivFun.symm z, (1 : E)]
  let Y := q.lat.intersection S
  let X := writtenPlaneLineCoefficients T z
  let C := Matrix.of (rankBasis n X)
  let m := (periodRegular T (primePowerPlaneLineNorm T w z)).det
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
    change (periodRegular T (primePowerPlaneLineNorm T w z)).det = _
    rw [periodRegular_eq_of_table hT, ← Algebra.norm_eq_matrix_det θ]
    exact congrArg (Algebra.norm ℚ) (primePowerPlaneLineNorm_eq hT hOne w z)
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

end PrimeFiltration
