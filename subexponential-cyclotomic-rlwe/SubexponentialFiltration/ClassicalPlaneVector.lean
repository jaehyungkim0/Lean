import SubexponentialFiltration.GramBlock
import PrimeFiltration.PrimePowerSamplerWrite
import PrimeFiltration.SmoothTotientFirstMoment
import QL.P01.Lemmas.LatticeOver

namespace SubexponentialFiltration

open QL QL.P01 PrimeFiltration PrimeFiltration.OneField Matrix Module NumberField Common Real

/-- An actual vector in the written plane coordinates. The computed
integer coefficients belong to the original full integer basis. -/
noncomputable def classicalPlaneVector {n D : ℕ} (k : ℕ)
    (T : Fin n → Fin n → Fin n → ℚ) (basis : Fin D → Fin 2 → Fin n → ℚ)
    (G : Matrix (Fin 2) (Fin 2) (Fin n → ℚ)) : Fin 2 → Fin n → ℚ :=
  ∑ i, gramBlockVector k (periodLatticeTrGram T basis G) i • basis i

theorem traceMatrix_inner {E J : Type} [Field E] [NumberField E] [IsTotallyReal E]
    [Fintype J] (h : Metric E (Fin 2)) (G : Matrix (Fin 2) (Fin 2) E) (hOver : h.Over G)
    (e : J → Fin 2 → E) :
    (trGram G e).map (Rat.castHom ℝ) = Matrix.of (fun i j => h.inner (e i) (e j)) := by
  ext i j
  change (tr ((e i) ⬝ᵥ G *ᵥ (e j)) : ℝ) = h.inner (e i) (e j)
  exact (hOver.inner_eq _ _).symm

private theorem gramBlockDet {E : Type} [Field E] [NumberField E] [IsTotallyReal E]
    (M : HermitianLattice E (Fin 2)) (full : M.rank = 2) (basis : Basis (Fin (2*finrank ℚ E)) ℤ
      (M.carrierModule.restrictScalars ℤ)) {G : Matrix (Fin 2) (Fin 2) E} (hOver : M.metric.Over G) :
    let d := 2*finrank ℚ E
    let H := trGram G (fun i => (basis i : Fin 2 → E))
    (H.det : ℝ)^(1/(d : ℝ)) = (intCovol E)^(2/(finrank ℚ E : ℝ))*Real.exp (-M.deg) := by
  intro d H
  have pos : (0 : ℝ) < finrank ℚ E := Nat.cast_pos.mpr finrank_pos
  have heq : (H.det : ℝ) = (M.metric.covol M.carrierModule)^2 := by
    have eq := RingHom.map_det (Rat.castHom ℝ) H
    change (H.det : ℝ) = (H.map (Rat.castHom ℝ)).det at eq
    rw [eq, traceMatrix_inner M.metric G hOver]
    exact (M.metric.covol_sq basis).symm
  have cov : M.metric.covol M.carrierModule =
      intCovol E ^ 2 * Real.exp (-((finrank ℚ E : ℝ)*M.deg)) := by
    rw [M.metric.covol_eq (M.fg_of_le le_rfl), show moduleRank M.carrierModule = 2 from full]
  rw [heq,cov,mul_pow, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast ((intCovol E)^2),
    ← Real.rpow_mul (by positivity), ← Real.rpow_natCast (intCovol E), ← Real.rpow_mul (by positivity),
    ← Real.exp_nat_mul, ← Real.exp_mul]
  dsimp only [d]
  push_cast
  congr 1
  · congr 1
    field_simp
  · congr 1
    field_simp

set_option maxHeartbeats 1400000 in
theorem classicalPlaneVector_spec {m n k : ℕ} [NeZero m]
    {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {m} ℚ K]
    {ζ : K} {F : IntermediateField ℚ K} [IsTotallyReal F]
    {θ : Basis (Fin n) ℚ F} {T : Fin n → Fin n → Fin n → ℚ}
    (_root : IsPrimitiveRoot ζ m) (hT : IsMultiplicationTable θ T)
    (M : HermitianLattice F (Fin 2)) (full : M.rank = 2)
    (basis : Basis (Fin (2*finrank ℚ F)) ℤ (M.carrierModule.restrictScalars ℤ))
    (E : Fin (2*finrank ℚ F) → Fin 2 → Fin n → ℚ)
    (hE : ∀ i a, θ.equivFun.symm (E i a) = (basis i).1 a)
    (G : Matrix (Fin 2) (Fin 2) (Fin n → ℚ)) (hOver : M.metric.Over (G.map θ.equivFun.symm)) :
    let d := 2*finrank ℚ F
    let z := classicalPlaneVector k T E G
    let v := fun j => θ.equivFun.symm (z j)
    let H := if 1 ≤ k ∧ k+1 < d then 2 * (√(k+1 : ℕ))^((d-1 : ℝ)/k) else √(d : ℝ)
    v ∈ M.carrierModule ∧ v ≠ 0 ∧
      M.deg/2 - Real.log (√(2*(m : ℝ))*H) ≤ M.metric.degree (M.line v).1 := by
  classical
  intro d z v H
  let G₀ := G.map θ.equivFun.symm
  let e (i : Fin d) := (basis i : Fin 2 → F)
  let Q := periodLatticeTrGram T E G
  have eqq : Q = trGram G₀ e := by
    change periodLatticeTrGram T E G = _
    rw [periodLatticeTrGram_eq_of_table hT]
    congr
    funext i a
    exact hE i a
  let emb := M.metric.emb
  have qReal : Q.map (Rat.castHom ℝ) = Matrix.gram ℝ (fun i => emb (e i)) := by
    rw [eqq, traceMatrix_inner M.metric G₀ hOver]
    ext i j
    exact (M.metric.inner_emb _ _).symm
  have hQ : Q.PosDef := posDef_map_ratCast_iff.mp (qReal.symm ▸
    posDef_gram_of_linearIndependent (M.metric.realizes_emb.isBasis basis).indep)
  have hd : 0 < d := Nat.mul_pos (by decide) finrank_pos
  obtain ⟨nonzero, low⟩ := gramBlockVector_correct hd Q hQ (k := k)
  let c := gramBlockVector k Q
  let w := basis.equivFun.symm c
  have vEq : v = (w : Fin 2 → F) := by
    funext a
    simp only [v,z,classicalPlaneVector,Finset.sum_apply,Pi.smul_apply,map_sum,map_zsmul,hE,
      w,Basis.equivFun_symm_apply,AddSubmonoidClass.coe_finsetSum,SetLike.val_smul]
    rfl
  have nz : v ≠ 0 := by
    rw [vEq]
    intro h
    change c ≠ 0 at nonzero
    have zero : w = 0 := Subtype.ext h
    apply nonzero
    exact basis.equivFun.symm.injective (by simpa only [map_zero] using zero)
  have mem : v ∈ M.carrierModule := vEq ▸ w.2
  have normEq : M.metric.norm v ^ 2 = (quadZ Q c : ℝ) := by
    have qCast : (quadZ Q c : ℝ) = quad (Q.map (Rat.castHom ℝ)) (fun i => (c i : ℝ)) := by
      simp [quadZ,quad_apply,dotProduct,mulVec,ratV]
    rw [qCast,qReal,QL.quad_gram,← M.metric.norm_emb]
    apply congrArg (fun y => ‖y‖ ^ 2)
    change emb v = _
    rw [vEq]
    simp only [w,Basis.equivFun_symm_apply,AddSubmonoidClass.coe_finsetSum,SetLike.val_smul,
      map_sum,map_zsmul,Int.cast_smul_eq_zsmul,e]
  have cov := gramBlockDet M full basis hOver
  have scale : (Q.det : ℝ)^(1/(d : ℝ)) =
      (intCovol F)^(2/(finrank ℚ F : ℝ))*Real.exp (-M.deg) := by
    rw [eqq]
    exact cov
  rw [scale] at low
  change (quadZ Q c : ℝ) ≤ 2 * H^2 * _ at low
  have disc := cyclotomic_integerCovol_le (m := m) F
  have fpos : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.mpr finrank_pos
  have power : (intCovol F)^(2/(finrank ℚ F : ℝ)) ≤ (m : ℝ) := by
    have power := Real.rpow_le_rpow (QL.intCovol_pos (E := F)).le disc (by positivity : 0 ≤ 2/(finrank ℚ F : ℝ))
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at power
    rw [show (finrank ℚ F : ℝ)*(2/(finrank ℚ F : ℝ)) = 2 by field_simp,
      Real.rpow_two, Real.sq_sqrt (Nat.cast_nonneg m)] at power
    exact power
  have normBound : M.metric.norm v ^ 2 ≤ (√(2*(m : ℝ))*H*Real.exp (-M.deg/2))^2 := by
    rw [normEq, mul_pow, mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul]
    refine low.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right power (Real.exp_nonneg _))
      (show 0 ≤ 2*H^2 by positivity)).trans_eq ?_)
    norm_num only [Nat.cast_ofNat]
    rw [show (2 : ℝ) * (-M.deg/2) = -M.deg by ring]
    ring
  have Hpos : 0 < H := by dsimp [H]; split <;> positivity
  have hi := le_of_sq_le_sq normBound (by positivity)
  have normPos : 0 < M.metric.norm v := by
    rw [← M.metric.norm_emb, norm_pos_iff]
    exact mt (M.metric.emb_injective.eq_iff' (map_zero M.metric.emb)).mp nz
  have log := Real.log_le_log normPos hi
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at log
  exact ⟨mem,nz, (by linarith only [log] : M.deg/2-Real.log (√(2*(m : ℝ))*H) ≤
    -Real.log (M.metric.norm v)).trans (M.neg_log_norm_le_deg_line mem nz)⟩

theorem classicalPlaneVector_spec_of_dim {m n k d : ℕ} [NeZero m]
    {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {m} ℚ K]
    {ζ : K} {F : IntermediateField ℚ K} [IsTotallyReal F]
    {θ : Basis (Fin n) ℚ F} {T : Fin n → Fin n → Fin n → ℚ}
    (root : IsPrimitiveRoot ζ m) (hT : IsMultiplicationTable θ T)
    (M : HermitianLattice F (Fin 2)) (full : M.rank = 2) (hd : d = 2*finrank ℚ F)
    (basis : Basis (Fin d) ℤ (M.carrierModule.restrictScalars ℤ))
    (E : Fin d → Fin 2 → Fin n → ℚ)
    (hE : ∀ i a, θ.equivFun.symm (E i a) = (basis i).1 a)
    (G : Matrix (Fin 2) (Fin 2) (Fin n → ℚ)) (hOver : M.metric.Over (G.map θ.equivFun.symm)) :
    let z := classicalPlaneVector k T E G
    let v := fun j => θ.equivFun.symm (z j)
    let H := if 1 ≤ k ∧ k+1 < d then 2 * (√(k+1 : ℕ))^((d-1 : ℝ)/k) else √(d : ℝ)
    v ∈ M.carrierModule ∧ v ≠ 0 ∧
      M.deg/2 - Real.log (√(2*(m : ℝ))*H) ≤ M.metric.degree (M.line v).1 := by
  subst d
  exact classicalPlaneVector_spec root hT M full basis E hE G hOver

end SubexponentialFiltration
