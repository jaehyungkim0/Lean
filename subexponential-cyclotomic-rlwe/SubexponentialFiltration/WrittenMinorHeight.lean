import SubexponentialFiltration.MinorHeight
import SubexponentialFiltration.WrittenParentBasis
import PrimeFiltration.SmoothTotientFirstMoment
import QL.LinAlg.Matrix.Cast

namespace SubexponentialFiltration

open QL QL.P01 PrimeFiltration OneField NumberField Module Matrix

noncomputable def minorInverseCap {d : ℕ} (G : Matrix (Fin d) (Fin d) ℚ) : ℕ :=
  1+∑ i, (G⁻¹ i i).num.natAbs

/-- An integer bound for all maximal minors of a positive-degree line
in the written parent basis. All inverse-Gram entries are exact rationals. -/
noncomputable def writtenMinorHeight {n : ℕ} (m : ℕ) (T : Fin n → Fin n → Fin n → ℚ)
    (x : WrittenLattice n 2) : ℕ :=
  let G := periodLatticeTrGram T (periodParentRows x) x.2
  (n*minorInverseCap G+1)^n*(m+1)^n

private theorem inverseCap_le {d : ℕ} (G : Matrix (Fin d) (Fin d) ℚ) (i : Fin d) :
    (G.map (Rat.castHom ℝ))⁻¹ i i ≤ (minorInverseCap G : ℝ) := by
  rw [inv_map_ringHom]
  change (G⁻¹ i i : ℚ).cast ≤ _
  let x := G⁻¹ i i
  have h : x ≤ (x.num.natAbs : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den x]
    apply (div_le_iff₀ (show (0 : ℚ) < x.den by exact_mod_cast x.pos)).mpr
    have hi : (x.num : ℚ) ≤ (x.num.natAbs : ℚ) := by
      simpa only [Int.cast_natCast] using (Int.cast_le (R := ℚ)).mpr (Int.le_natAbs (a := x.num))
    have j : (1 : ℚ) ≤ x.den := by exact_mod_cast x.pos
    exact hi.trans (le_mul_of_one_le_right (Nat.cast_nonneg (α := ℚ) x.num.natAbs) j)
  have sum : x.num.natAbs ≤ minorInverseCap G := by
    unfold minorInverseCap
    exact (Finset.single_le_sum (f := fun i => (G⁻¹ i i).num.natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
      (Nat.le_add_left _ _)
  exact (Rat.cast_le.mpr h).trans (by exact_mod_cast sum)

set_option maxHeartbeats 3500000 in
theorem writtenMinorHeight_spec {m n : ℕ} [NeZero m] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {m} ℚ K] {F : IntermediateField ℚ K} [IsTotallyReal F]
    {θ : Basis (Fin n) ℚ F} {T : Fin n → Fin n → Fin n → ℚ} (hT : IsMultiplicationTable θ T)
    (M : HermitianLattice F (Fin 2)) [M.Full] (x : WrittenLattice n 2) (hx : IsEncodingOf θ x M)
    (b : Basis (Fin (2*n)) ℤ (M.carrierModule.restrictScalars ℤ))
    (hb : ∀ i j, (b i).1 j = θ.equivFun.symm (periodParentRows x i j))
    (W : M.Saturated) (rank : moduleRank W.1 = 1) (pos : 0 ≤ M.metric.degree W.1)
    (a : Basis (Fin n) ℤ (W.1.restrictScalars ℤ)) (row : Fin n → Fin (2*n)) :
    let A : Matrix (Fin (2*n)) (Fin n) ℤ :=
      Matrix.of fun i j => b.equivFun ⟨(a j).val,W.2.le (a j).2⟩ i
    |(A.submatrix row id).det| ≤ (writtenMinorHeight m T x : ℤ) := by
  classical
  intro A
  let G := periodLatticeTrGram T (periodParentRows x) x.2
  let R := G.map (Rat.castHom ℝ)
  let C := minorInverseCap G
  let Z := A.map (Int.castRingHom ℝ)
  have matrix : R = Matrix.gram ℝ (fun i => M.metric.emb (b i).1) := by
    unfold R G
    rw [periodLatticeTrGram_eq_of_table hT]
    ext i j
    have eval (i : Fin (2*n)) : (fun s => θ.equivFun.symm (periodParentRows x i s)) = (b i).1 :=
      funext fun s => (hb i s).symm
    change ((tr ((fun s => θ.equivFun.symm (periodParentRows x i s)) ⬝ᵥ
      (x.2.map θ.equivFun.symm) *ᵥ (fun s => θ.equivFun.symm (periodParentRows x j s)))) : ℝ) = _
    rw [eval,eval,← hx.2.2.inner_eq,Matrix.gram_apply,M.metric.inner_emb]
  have rpos : R.PosDef := matrix.symm ▸
    posDef_gram_of_linearIndependent (M.metric.realizes_emb.isBasis b).indep
  have vec (i : Fin n) : (∑ j, Z j i • M.metric.emb (b j).1) = M.metric.emb (a i).1 := by
    let ai : M.carrierModule.restrictScalars ℤ := ⟨(a i).1,W.2.le (a i).2⟩
    have q := congrArg (fun z : M.carrierModule.restrictScalars ℤ => M.metric.emb z.1)
      (b.equivFun.symm_apply_apply ai)
    simpa only [Basis.equivFun_symm_apply,AddSubmonoidClass.coe_finsetSum,SetLike.val_smul,map_sum,
      map_zsmul,Int.cast_smul_eq_zsmul,ai,A,Z,Matrix.map_apply,Matrix.of_apply,Int.coe_castRingHom] using q
  have gramEq : Zᵀ*R*Z = Matrix.gram ℝ (fun i => M.metric.emb (a i).1) := by
    rw [matrix]
    ext i j
    rw [gram_apply,← vec i,← vec j]
    simp only [gram_apply,mul_apply,transpose_apply,sum_inner,inner_sum,real_inner_smul_left,inner_smul_right]
    exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
  have detEq : (Zᵀ*R*Z).det = M.metric.covol W.1 ^ 2 := by
    rw [gramEq,M.metric.covol_sq a]
    congr 1
    ext i j
    exact M.metric.inner_emb _ _
  have nn : finrank ℚ F = n := (finrank_eq_card_basis θ).trans (Fintype.card_fin _)
  have cov : M.metric.covol W.1 ≤ ((m : ℝ)+1)^n := calc
    _ ≤ (√(m : ℝ)) ^ finrank ℚ F :=
      (positiveLine_covol_le W rank pos).trans (cyclotomic_integerCovol_le (m := m) F)
    _ ≤ _ := by
      rw [nn]
      apply pow_le_pow_left₀ (Real.sqrt_nonneg _) _ n
      apply Real.sqrt_le_iff.mpr
      constructor
      · positivity
      · nlinarith [Nat.cast_nonneg (α := ℝ) m]
  have small := minor_sq_le_gram rpos Z row (Nat.cast_nonneg C) (inverseCap_le G)
  rw [detEq] at small
  have sq : (Z.submatrix row id).det ^ 2 ≤ ((n : ℝ)*C+1)^(2*n)*(((m : ℝ)+1)^n)^2 := by
    refine small.trans (mul_le_mul ?_ ?_ (sq_nonneg _) (by positivity))
    · rw [show 2*n = n*2 by omega,pow_mul]
      have s : (0 : ℝ) ≤ (n : ℝ)*C := by positivity
      have t : (1 : ℝ) ≤ (n : ℝ)*C+1 := by linarith
      have w := pow_le_pow_left₀ s (show (n : ℝ)*C ≤ (n : ℝ)*C+1 by linarith) n
      have u : (1 : ℝ) ≤ ((n : ℝ)*C+1)^n := one_le_pow₀ t
      exact w.trans (by nlinarith)
    · exact pow_le_pow_left₀ (M.metric.covol_pos (M.fg_of_le W.2.le)).le cov 2
  have bound : |(Z.submatrix row id).det| ≤ (writtenMinorHeight m T x : ℝ) := by
    apply abs_le_of_sq_le_sq _ (Nat.cast_nonneg _)
    unfold writtenMinorHeight
    push_cast
    rw [mul_pow,← pow_mul,Nat.mul_comm n 2]
    exact sq
  have cast : (Z.submatrix row id).det = ((A.submatrix row id).det : ℝ) :=
    (RingHom.map_det (Int.castRingHom ℝ) _).symm
  rw [cast] at bound
  exact_mod_cast bound

end SubexponentialFiltration
