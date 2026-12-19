import PrimeFiltration.SmoothTotientTarget
import PrimeFiltration.PrimeDecoderReadout
import QL.Papers.P01.Slopes
import QL.Papers.P01.Weyl
import QL.Lattice.Hermitian.Degree.Covolume
import QL.Data.ZModule.Basis
import QL.Data.Matrix.Det

namespace PrimeFiltration

open QL QL.P01 NumberField Module Matrix

local notation "Rows" => List (List (List ℤ))

section Fiber

variable {F : Type} [Field F] [NumberField F] {r N : ℕ}
  {X : HermitianLattice F (Fin r) ℂ}

/-- Decode the rows and solve for the first term that meets the coordinate-one fiber. -/
noncomputable def recoveryReadPoint (basis : Basis (Fin N) ℤ (X.carrierModule.restrictScalars ℤ))
    (h : Fin r) (rows : Rows) : Option (Fin r → F) :=
  primeDecoderReadChain (LinearMap.proj h) 1 (rows.map fun term =>
    term.map fun row => ∑ i : Fin N, row.getD i.val 0 • (basis i : Fin r → F))

/-- Any canonical term with a unique coordinate-one point suffices for readout. -/
theorem recoveryReadPoint_of_isolated
    (basis : Basis (Fin N) ℤ (X.carrierModule.restrictScalars ℤ)) (h : Fin r)
    {rows : Rows} (valid : IsFiltrationInBasis X basis rows)
    {W : X.SaturatedSubmodule} (term : IsTerm X W) {z : Fin r → F}
    (mem : z ∈ W.1) (one : z h = 1) (isolated : ∀ y ∈ W.1, y h = 1 → y = z) :
    recoveryReadPoint basis h rows = some z := by
  obtain ⟨chain, generates, order, complete⟩ := valid
  let asZ (W : X.SaturatedSubmodule) := W.1.restrictScalars ℤ
  apply primeDecoderReadChain_eq_some (terms := chain.map asZ) (W := asZ W)
  · apply List.forall₂_map_left_iff.mpr
    apply List.forall₂_map_right_iff.mpr
    apply generates.imp
    intro row V hv
    rw [show asZ V = _ from hv.2]
    congr 1
    ext x
    let decode (a : List ℤ) : Fin r → F :=
      ∑ i : Fin N, a.getD i.val 0 • (basis i : Fin r → F)
    change (∃ i : Fin (row.map decode).length, (row.map decode).get i = x) ↔
      ∃ a ∈ row, x = decode a
    constructor
    · rintro ⟨i, hi⟩
      obtain ⟨a, ha, eq⟩ := List.mem_map.mp (hi ▸ List.get_mem (row.map decode) i)
      exact ⟨a, ha, eq.symm⟩
    · rintro ⟨a, ha, rfl⟩
      exact List.mem_iff_get.mp (List.mem_map.mpr ⟨a, ha, rfl⟩)
  · exact List.pairwise_map.mpr (order.imp fun lt => lt.le)
  · exact List.mem_map.mpr ⟨W, (complete W).mpr term, rfl⟩
  · exact mem
  · exact one
  · exact isolated

end Fiber

section Certificate

variable {F : Type} [Field F] [NumberField F] {r N : ℕ}
  (X : HermitianLattice F (Fin r) ℂ)

/-- The minimum normalized determinant in the unit-covolume metric. -/
noncomputable def recoveryDeterminant : ℝ := Real.exp (-X.muMax.toReal)

private theorem recovery_len_pos (positive : 0 < X.rank) : 0 < X.degree.len := by
  by_contra! h
  have eq := X.degree.len_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h)
  have ranks := congrArg X.degree.rk eq
  rw [X.degree.rk_bot, X.degree_rk_top] at ranks
  omega

theorem recovery_first_slope (positive : 0 < X.rank) :
    X.muMax = (X.metric.submoduleSlope (X.degree.term 1).val : EReal) := by
  have eq := X.degree.muMaxOn_term (i := 0) (recovery_len_pos X positive)
  rw [Degree.term_zero] at eq
  change X.muMax = (X.degree.slope ⊥ (X.degree.term 1) : EReal) at eq
  exact eq.trans (congrArg (fun x : ℝ => (x : EReal)) (X.degree_slope_bot _))

/-- The first nonzero term attains the minimum among all nonzero submodules. -/
theorem recoveryDeterminant_le (Y : Submodule (𝓞 F) (Fin r → F))
    (sub : Y ≤ X.carrierModule) (nonzero : Y ≠ ⊥) (positive : 0 < X.rank) :
    recoveryDeterminant X ≤ Real.exp (-X.metric.submoduleSlope Y) := by
  have bound := X.mu_le_muMax sub nonzero
  rw [recovery_first_slope X positive] at bound
  unfold recoveryDeterminant
  rw [recovery_first_slope X positive, EReal.toReal_coe]
  exact Real.exp_le_exp.mpr (neg_le_neg (EReal.coe_le_coe_iff.mp bound))

/-- The second output matrix represents the first nonzero term. -/
theorem recovery_first_rows
    (basis : Basis (Fin N) ℤ (X.carrierModule.restrictScalars ℤ))
    (positive : 0 < X.rank) {rows : Rows} (valid : IsFiltrationInBasis X basis rows) :
    ∃ zero first tail, rows = zero :: first :: tail ∧
      (X.degree.term 1).val.restrictScalars ℤ = Submodule.span ℤ
        {x | ∃ row ∈ first, x = ∑ i : Fin N, row.getD i.val 0 • (basis i : Fin r → F)} := by
  obtain ⟨chain, generates, ordered, complete⟩ := valid
  change chain.Pairwise (· < ·) at ordered
  have terms (W : X.Saturated) : W ∈ chain ↔ X.degree.IsTerm W :=
    (complete W).trans isTerm_iff_library
  have botMem := (terms ⊥).mpr X.degree.isTerm_bot
  have firstMem := (terms (X.degree.term 1)).mpr (X.degree.isTerm_term 1)
  have botLt : ⊥ < X.degree.term 1 :=
    X.degree.term_lt_term (i := 0) Nat.zero_lt_one (recovery_len_pos X positive)
  cases generates with
  | nil => simp at botMem
  | @cons zero Y rs Ys gen rest =>
    have Ybot : Y = (⊥ : X.Saturated) := by
      rcases List.mem_cons.mp botMem with eq | hm
      · exact eq.symm
      · exact False.elim (((List.pairwise_cons.mp ordered).1 _ hm).not_ge (bot_le : (⊥ : X.Saturated) ≤ Y))
    subst Y
    have firstTail : X.degree.term 1 ∈ Ys :=
      (List.mem_cons.mp firstMem).resolve_left botLt.ne'
    cases rest with
    | nil => simp at firstTail
    | @cons first W tail Ws genFirst rest =>
      have Wfirst : W = X.degree.term 1 := by
        rcases List.mem_cons.mp firstTail with eq | hm
        · exact eq.symm
        have botW := (List.pairwise_cons.mp ordered).1 W (by simp)
        have termW := (terms W).mp (by simp)
        obtain ⟨i, _, eq⟩ := X.degree.isTerm_iff.mp termW
        have ipos : 1 ≤ i := by
          by_contra! hi
          have iz : i = 0 := by omega
          exact botW.ne' (by simpa [iz] using eq)
        have lt := (List.pairwise_cons.mp ordered.tail).1 _ hm
        exact False.elim (lt.not_ge (eq ▸ X.degree.term_mono ipos))
      exact ⟨zero, first, tail, rfl, Wfirst ▸ genFirst.2⟩

end Certificate

section RationalCertificate

variable {F : Type} [Field F] [NumberField F] {r N : ℕ}
  (X : HermitianLattice F (Fin r) ℂ)

private def recoveryCoordinateSpan (N : ℕ) (rows : List (List ℤ)) :
    Submodule ℤ (Fin N → ℤ) :=
  Submodule.span ℤ {x | ∃ row ∈ rows, x = fun i => row.getD i.val 0}

private noncomputable def recoveryRowDeterminant (G : Matrix (Fin N) (Fin N) ℚ)
    (Y : Submodule ℤ (Fin N → ℤ)) : ℚ :=
  let A := Matrix.of fun i j => (zgen Y i j : ℚ)
  (A * G * Aᵀ).det

/-- Compare the first term's normalized determinant with a rational multiple
of the square root of a rational squared augmentation weight. -/
noncomputable def recoveryCheck (G : Matrix (Fin N) (Fin N) ℚ)
    (scalarCovolSq weightSq : ℚ) (degree : ℕ) (rows : Rows) : Bool :=
  let Y := recoveryCoordinateSpan N (rows.getD 1 [])
  decide (scalarCovolSq ^ (finrank ℤ Y / degree) *
    (4 * weightSq) ^ finrank ℤ Y < recoveryRowDeterminant G Y)

/-- Given the written scalar data and trace Gram matrix, checking the public
certificate has polynomial bit complexity uniformly in the basis dimension. -/
theorem recoveryCheck_poly {Γ : Ctx} {N degree : Γ.ι → ℕ}
    {G : ∀ i, Matrix (Fin (N i)) (Fin (N i)) ℚ}
    {cs w : Γ.ι → ℚ} {rows : Γ.ι → Rows}
    (hN : PolyU Γ N) (hd : Poly Γ degree) (hG : Poly Γ G)
    (hc : Poly Γ cs) (hw : Poly Γ w) (hr : Poly Γ rows) :
    Poly Γ fun i => recoveryCheck (G i) (cs i) (w i) (degree i) (rows i) := by
  let Y i := recoveryCoordinateSpan (N i) ((rows i).getD 1 [])
  have projected : Poly Γ (fun i => ((rows i).getD 1 []).map fun row (j : Fin (N i)) =>
      row.getD j.val (0 : ℤ)) := by
    apply (hr.list_getD (Poly.const 1) Poly.nil).list_map
    apply Poly.lam (PolyEnum.fin hN.weaken)
    exact Poly.var.weaken.list_getD Poly.var.fin_val (Poly.const 0)
  have hY : Poly Γ Y := by
    apply (Poly.zspan_list (Poly.pi_zero (PolyEnum.fin hN) (Poly.const (0 : ℤ))) projected).congr
    intro i
    unfold Y recoveryCoordinateSpan
    congr 1
    ext x
    simp [List.mem_map, eq_comm]
  let n i := finrank ℤ (Y i)
  have hn : PolyU Γ n := hY.un_zrank
  let en := PolyEnum.fin hn
  let eN := PolyEnum.fin hN
  let A (i : Γ.ι) := Matrix.of (fun j k => (zgen (Y i) j k : ℚ))
  have z : Poly Γ (fun i => zgen (Y i)) :=
    (hY.rankBasis en).congr fun i => rankBasis_eq (Y i)
  have hA : Poly Γ A := Poly.lam en (Poly.lam eN.weaken
    ((z.weaken.weaken.app Poly.var.weaken).app Poly.var).rat_intCast)
  have trans := Poly.transpose eN hA en
  have first : Poly Γ (fun i => A i * G i) := Poly.matrix_mul (Poly.const (1 : ℚ)) eN hA hG
  have hprod : Poly Γ (fun i => A i * G i * (A i)ᵀ) :=
    Poly.matrix_mul (Poly.const (1 : ℚ)) en first trans
  have qr : PolyU Γ (fun i => n i / degree i) :=
    PolyU.of_bd (hn.toPoly.nat_div hd) (hn.bd.of_le fun _ => Nat.div_le_self ..)
  exact (((hc.rat_pow qr).rat_mul (((Poly.const (4 : ℚ)).rat_mul hw).rat_pow hn)).rat_lt
    (Poly.det (Poly.const (1 : ℚ)) hprod)).decide

private theorem recoveryRowDeterminant_eq
    (basis : Basis (Fin N) ℤ (X.carrierModule.restrictScalars ℤ))
    (G : Matrix (Fin N) (Fin N) ℚ)
    (gram : ∀ i j, (G i j : ℝ) = X.metric.inner (basis i) (basis j))
    (W : X.Saturated) (rows : List (List ℤ))
    (span : W.val.restrictScalars ℤ = Submodule.span ℤ
        {x | ∃ row ∈ rows, x = ∑ i : Fin N, row.getD i.val 0 • (basis i : Fin r → F)}) :
    let Y := recoveryCoordinateSpan N rows
    finrank ℤ Y = moduleRank W.val * finrank ℚ F ∧
      (recoveryRowDeterminant G Y : ℝ) = X.metric.covol W.val ^ 2 := by
  classical
  intro Y
  let f := (X.carrierModule.restrictScalars ℤ).subtype.comp basis.equivFun.symm.toLinearMap
  have f_eq (a : Fin N → ℤ) : f a = ∑ i, a i • (basis i : Fin r → F) := by
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, Basis.equivFun_symm_apply, map_sum]
    simp
  have image : Y.map f = W.val.restrictScalars ℤ := by
    rw [span, show Y = recoveryCoordinateSpan N rows from rfl]
    unfold recoveryCoordinateSpan
    rw [Submodule.map_span]
    congr 1
    ext x
    constructor
    · rintro ⟨a, ⟨row, mem, rfl⟩, rfl⟩
      exact ⟨row, mem, f_eq _⟩
    · rintro ⟨row, mem, rfl⟩
      exact ⟨_, ⟨row, mem, rfl⟩, f_eq _⟩
  let iso := (Y.equivMapOfInjective f (Subtype.val_injective.comp basis.equivFun.symm.injective)).trans
    (LinearEquiv.ofEq _ _ image)
  let b := (isBasis_zgen (X := Y) (Submodule.FG.of_finite (N := Y))).toBasis.map iso
  have b_eq (i) : (b i : Fin r → F) = f (zgen Y i) := by
    change f (((isBasis_zgen (X := Y) (Submodule.FG.of_finite (N := Y))).toBasis i : Y) :
      Fin N → ℤ) = _
    rw [IsBasis.coe_toBasis]
  refine ⟨iso.finrank_eq.trans finrank_int_eq_moduleRank_mul, ?_⟩
  have covol : X.metric.covol W.val ^ 2 =
      (Matrix.of fun i j => X.metric.inner (b i) (b j)).det := X.metric.covol_sq (W := W.val) b
  rw [covol]
  unfold recoveryRowDeterminant
  rw [Rat.cast_det]
  congr 1
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.of_apply, Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast, gram, b_eq, f_eq]
  simp_rw [← X.metric.inner_emb, map_sum, map_zsmul, sum_inner, inner_sum,
    ← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_left, real_inner_smul_right, Finset.sum_mul]
  conv_lhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro c _
  ring

/-- The rational determinant comparison is equivalent to the strict separation
certificate whenever the homogeneous filtration is exact. -/
theorem recoveryCheck_iff
    (basis : Basis (Fin N) ℤ (X.carrierModule.restrictScalars ℤ))
    (positive : 0 < X.rank) {rows : Rows} (valid : IsFiltrationInBasis X basis rows)
    (G : Matrix (Fin N) (Fin N) ℚ)
    (gram : ∀ i j, (G i j : ℝ) = X.metric.inner (basis i) (basis j))
    {cs w : ℚ} {weight : ℝ} (hw : 0 < weight)
    (cs_eq : (cs : ℝ) = intCovol F ^ 2) (w_eq : (w : ℝ) = weight ^ 2) :
    recoveryCheck G cs w (finrank ℚ F) rows = true ↔ 2*weight < recoveryDeterminant X := by
  obtain ⟨zero, first, tail, rfl, span⟩ := recovery_first_rows X basis positive valid
  let Y := recoveryCoordinateSpan N first
  let W := X.degree.term 1
  let s := moduleRank W.val
  let n := finrank ℚ F
  have npos : 0 < n := finrank_pos
  have spos : 0 < s := by
    have h := X.degree.rk_strictMono
      (X.degree.term_lt_term (i := 0) Nat.zero_lt_one (recovery_len_pos X positive))
    rw [Degree.term_zero, X.degree.rk_bot] at h
    exact h
  have ⟨rank, det⟩ := recoveryRowDeterminant_eq X basis G gram W first span
  change finrank ℤ Y = s*n at rank
  have div : finrank ℤ Y / n = s := by rw [rank, Nat.mul_div_cancel _ npos]
  change decide (cs ^ (finrank ℤ Y / n) * (4*w) ^ finrank ℤ Y <
    recoveryRowDeterminant G Y) = true ↔ _
  rw [decide_eq_true_eq]
  rw [div, rank, ← Rat.cast_lt (K := ℝ)]
  push_cast
  rw [cs_eq, w_eq, det, X.metric.covol_eq (X.fg_of_le W.property.le)]
  have expEq : Real.exp (-(n * X.metric.degree W.val)) =
      recoveryDeterminant X ^ (s*n) := by
    rw [recoveryDeterminant, recovery_first_slope X positive, EReal.toReal_coe, ← Real.exp_nat_mul]
    congr 1
    change -(↑n * X.metric.degree W.val) = (↑(s*n) : ℝ) * -(X.metric.degree W.val / s)
    have : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr spos.ne'
    push_cast
    field_simp
  rw [expEq]
  change (intCovol F ^ 2)^s * ((4 : ℝ)*weight^2)^(s*n) <
    (intCovol F ^ s * recoveryDeterminant X ^ (s*n))^2 ↔ _
  rw [mul_pow (intCovol F ^ s), ← pow_mul (intCovol F) s 2, Nat.mul_comm s 2,
    pow_mul (intCovol F) 2 s]
  have powSq : (4 : ℝ) * weight ^ 2 = (2 * weight)^2 := by ring
  rw [powSq, mul_lt_mul_iff_of_pos_left (pow_pos (pow_pos intCovol_pos 2) s)]
  rw [← pow_mul, ← pow_mul, Nat.mul_comm 2 (s*n)]
  exact pow_lt_pow_iff_left₀ (by positivity) ((Real.exp_pos _).le) (Nat.mul_ne_zero
    (Nat.mul_ne_zero spos.ne' npos.ne') (by decide))

/-- Rational Gram matrix of the degree-normalized trace form in a supplied basis. -/
noncomputable def recoveryTraceGram (basis : Basis (Fin N) ℤ (X.carrierModule.restrictScalars ℤ))
    (G : Matrix (Fin r) (Fin r) F) (conj : F →+* F) : Matrix (Fin N) (Fin N) ℚ :=
  Matrix.of fun i j => Algebra.trace ℚ F
    ((fun t => conj ((basis j : Fin r → F) t)) ⬝ᵥ G *ᵥ (basis i : Fin r → F)) / finrank ℚ F

theorem recoveryTraceGram_eq (basis : Basis (Fin N) ℤ (X.carrierModule.restrictScalars ℤ))
    (G : Matrix (Fin r) (Fin r) F) (conj : F →+* F)
    (gramEq : ∀ v, X.metric.gram v = G.map v)
    (conjugates : ∀ (v : F →+* ℂ) x, v (conj x) = star (v x)) (i j : Fin N) :
    (recoveryTraceGram X basis G conj i j : ℝ) = X.metric.inner (basis i) (basis j) := by
  let z := (fun t => conj ((basis j : Fin r → F) t)) ⬝ᵥ G *ᵥ (basis i : Fin r → F)
  have atPlace (v : Place F ℂ) : v z = X.metric.bilinearAt v (basis i) (basis j) := by
    rw [Metric.bilinearAt, Metric.form_eq, gramEq]
    simp [z, dotProduct, mulVec, map_sum, map_mul, conjugates, QL.atPlace]
  have trace := congrArg Complex.re (trace_eq_sum (𝕜 := ℂ) z)
  rw [show (∑ v : Place F ℂ, v z).re = ∑ v : Place F ℂ, (v z).re from
    map_sum Complex.reAddGroupHom _ _] at trace
  simp only [Complex.ratCast_re] at trace
  unfold recoveryTraceGram Metric.inner mean
  rw [Matrix.of_apply, Rat.cast_div, Rat.cast_natCast]
  exact congrArg (fun x : ℝ => x / finrank ℚ F)
    (trace.trans (Finset.sum_congr rfl fun v _ => congrArg Complex.re (atPlace v)))

/-- The square of the scalar covolume in the normalized trace metric. -/
noncomputable def recoveryScalarCovolSq (F : Type) [Field F] [NumberField F] : ℚ :=
  |(NumberField.discr F : ℚ)| / (finrank ℚ F : ℚ) ^ finrank ℚ F

theorem recoveryScalarCovolSq_eq (F : Type) [Field F] [NumberField F] :
    (recoveryScalarCovolSq F : ℝ) = intCovol F ^ 2 := by
  unfold recoveryScalarCovolSq intCovol
  push_cast
  rw [Real.sq_sqrt (by positivity)]

end RationalCertificate

end PrimeFiltration
