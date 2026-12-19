import SubexponentialFiltration.WrittenScalarRound
import PrimeFiltration.SmoothTotientSchedulerDeterminant
import PrimeFiltration.PrimePowerWeylSharpBasis

namespace SubexponentialFiltration

open QL QL.P01 QL.Shape PrimeFiltration OneField RankOne Matrix Module NumberField
open scoped ENNReal

/-- The orthogonal metric factors and their coefficient ideals may come
from the same block or from two different blocks. In either case their
tensor line is the determinant line of the written direct sum. -/
noncomputable def splitProductRound {n : ℕ} (m tries : ℕ)
    (T : Fin (n+1) → Fin (n+1) → Fin (n+1) → ℚ) (one : Fin (n+1) → ℚ)
    (y : WrittenLattice (n+1) 2) (center : Fin (n+1) → ℚ) :
    Alg SamplingAndCoins (Option (Fin (n+1) → ℚ)) :=
  let line := writtenDeterminantUniform T y
  let g := y.2 0 0
  let h := y.2 1 1
  let basis : Fin (n+1) → Fin 1 → Fin (n+1) → ℚ := fun j _ =>
    periodSharpLineBasis T (fun j k => (line.1 0).2 j k / (line.1 0).1) (primePowerSharpRows T) j
  (Alg.tries tries (smoothDeterminantDescent m T one y 1)).andThen fun out =>
    let a := tablePowerMajorizedTriple T one (line.2 0 0) 1 out
    Alg.tries tries (writtenScalarRound m T basis a.1 a.2.1 center g h
       (periodRootTolerance ((n+1)*m) (n+1) a.2.2))

theorem scalarRoundingTolerance {m n : ℕ} (hn : 0 < n) (hm : 0 < m) {s : ℚ} (hs : 0 < s) :
    latticeRoundingTheta (n*m) n 1 * √(s : ℝ) ≤ periodRootTolerance (n*m) n s := by
  obtain ⟨pos,sq,_⟩ := periodRootTolerance_spec (n*m) n (Nat.mul_pos hn hm) hn hs
  have lg : 0 ≤ Real.log (20*(n : ℝ)) := Real.log_nonneg (by
    have h : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith only [h])
  have sq' : (latticeRoundingTheta (n*m) n 1 * √(s : ℝ))^2 ≤
      (periodRootTolerance (n*m) n s : ℝ)^2 := by
    unfold latticeRoundingTheta
    rw [mul_one]
    simp only [mul_pow,Real.sq_sqrt lg,Real.sq_sqrt (Rat.cast_nonneg.mpr hs.le)]
    exact le_trans (by ring_nf; exact le_rfl) sq
  exact le_of_sq_le_sq sq' (Rat.cast_nonneg.mpr pos.le)

set_option maxHeartbeats 2900000 in
theorem splitProductRound_spec {m n tries : ℕ} [NeZero m]
    {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {m} ℚ K]
    {ζ : K} {F : IntermediateField ℚ K} [IsTotallyReal F] [SphereFacts]
    {θ : Basis (Fin (n+1)) ℚ F} {T : Fin (n+1) → Fin (n+1) → Fin (n+1) → ℚ}
    (root : IsPrimitiveRoot ζ m) (B : Basis (Fin (n+1)) ℤ (𝓞 F)) (hB : ∀ i, (B i : F) = θ i)
    (hT : IsMultiplicationTable θ T) (one : Fin (n+1) → ℚ) (hOne : θ.equivFun.symm one = 1)
    (y : WrittenLattice (n+1) 2) (U : LatData F (Fin 2)) (hy : IsEncodingOf θ y U.lat)
    (v₀ : Place F) (center : Fin (n+1) → ℚ)
    (diag : U.T = diagonal ![θ.equivFun.symm (y.2 0 0),θ.equivFun.symm (y.2 1 1)])
    {rho : ℚ}
    (budget : ∀ {s : ℚ}, 0 < s → Real.log (s : ℝ) ≤ 2*U.lat.deg+1+
      2*Real.log (320*(((n+1)*m : ℕ) : ℝ)*(n+1 : ℕ)*√(periodRootLog (n+1) : ℝ)) →
        periodRootTolerance ((n+1)*m) (n+1) s ≤ rho)
    (answers : AllowedAnswers SamplingAndCoins) :
    let run := splitProductRound m tries T one y center
    let I := U.ideal 0*U.ideal 1
    run.Abides answers (OnInstance (n+1)) (fun out => ∀ u ∈ out,
      θ.equivFun.symm u ∈ (I⁻¹ : FractionalIdealOf F) ∧
      AbsLe (scalarOffDiagonal fun _ : Fin 1 => θ.equivFun.symm (u-center)) ((rho : F) • U.T)) ∧
    run.prob gauss (· = none) ≤ (1/2 : ℝ≥0∞)^tries+(1/2 : ℝ≥0∞)^tries := by
  intro run I
  let g := θ.equivFun.symm (y.2 0 0)
  let h := θ.equivFun.symm (y.2 1 1)
  let line := writtenDeterminantUniform T y
  have gp (v : Place F) : 0 < v g := by
    have positive := (U.pos v).diag_pos (i := (0 : Fin 2))
    rw [diag] at positive
    simpa [g] using positive
  have hp (v : Place F) : 0 < v h := by
    have positive := (U.pos v).diag_pos (i := (1 : Fin 2))
    rw [diag] at positive
    simpa [h] using positive
  let W : LatData F (Fin 1) := ⟨fun _ => I, fun _ => mul_ne_zero (U.ne 0) (U.ne 1),
    formMatrix (g*h), fun v => by
      have eq : (formMatrix (g*h)).map v = diagonal ![v g*v h] := by
        ext i j
        fin_cases i
        fin_cases j
        simp [formMatrix]
      rw [eq,Matrix.posDef_diagonal_iff]
      intro i
      fin_cases i
      exact mul_pos (gp v) (hp v)⟩
  let S := NLat.sphere W
  obtain ⟨facts, value⟩ := primePowerDeterminantUniform_spec hT B hB y U hy (by decide) v₀
  have hed : θ.equivFun.symm (line.2 0 0) = g*h := by
    change θ.equivFun.symm (line.2 0 0) = _ at value
    rw [value,diag,det_diagonal,Fin.prod_univ_two]
    rfl
  let C : Matrix (Fin (n+1)) (Fin (n+1)) ℚ :=
    Matrix.of fun j k => (line.1 0).2 j k / (line.1 0).1
  let basis : Fin (n+1) → Fin 1 → Fin (n+1) → ℚ := fun j _ =>
    periodSharpLineBasis T C (primePowerSharpRows T) j
  have sp : Submodule.span ℤ (Set.range fun j => θ.equivFun.symm (C j)) =
      (I : Submodule (𝓞 F) F).restrictScalars ℤ := by
    change Submodule.span ℤ (Set.range (idealVector θ line 0)) = _
    simpa only [I,Fin.prod_univ_two] using facts
  have rows : IsZBasis (sharpMod W.lat.carrierModule) (fun j i => θ.equivFun.symm (basis j i)) :=
    primePowerSharpLineBasis_spec hT B hB C I (W.ne 0) sp
  have pre (ans : AllowedAnswers SamplingAndCoins) :=
    smoothDeterminantDescent_spec root B hB hT one hOne v₀ y U hy (by decide) 1 ans
  have round (ans : AllowedAnswers SamplingAndCoins) (out : (Fin (n+1) → ℚ) × ℚ)
      (trace : (smoothDeterminantDescent m T one y 1).Out ans (some out)) :
      let a := tablePowerMajorizedTriple T one (line.2 0 0) 1 out
      let tol := periodRootTolerance ((n+1)*m) (n+1) a.2.2
      let run := writtenScalarRound m T basis a.1 a.2.1 center (y.2 0 0) (y.2 1 1) tol
      (run.Abides ans (OnInstance (n+1)) (fun out => ∀ u ∈ out,
        S.Rounded scalarOffDiagonal (scalarBlockMetric g h) tol
          (fun _ => θ.equivFun.symm center) (fun _ => θ.equivFun.symm u)) ∧
        run.prob gauss (· = none) ≤ 1/2) ∧ tol ≤ rho := by
    obtain ⟨pos,_,quality,log⟩ := (pre ans).1.sure _ trace out rfl
    let a := tablePowerMajorizedTriple T one (line.2 0 0) 1 out
    have same : S.toHermitianLattice = powerLine (∏ j, U.ideal j)
        (θ.equivFun.symm (line.2 0 0)) pos 1 := by
      apply HermitianLattice.ext
      · change directSumOfIdeals (fun _ : Fin 1 => I) = directSumOfIdeals _
        simp only [I,Fin.prod_univ_two,pow_one]
      · apply Metric.ext
        funext v
        change (formMatrix (g*h)).map v =
          (formMatrix ((θ.equivFun.symm (line.2 0 0))^1)).map v
        rw [pow_one,hed]
    have maj : S.IsMajorized ⟨formMatrix (θ.equivFun.symm a.1),formMatrix (θ.equivFun.symm a.2.1),a.2.2⟩ :=
      tablePowerMajorized_isMajorized hT one hOne _ _ pos 1 S same out quality
    have tol := scalarRoundingTolerance (Nat.succ_pos n) (NeZero.pos m) maj.s_pos
    have raw := writtenScalarRound_spec root hT (Nat.succ_pos n) W _ rows a.1 a.2.1 center
      (y.2 0 0) (y.2 1 1) a.2.2 _ maj rfl gp hp tol ans
    exact ⟨raw,budget maj.s_pos (by simpa only [tablePowerMajorizedTriple,Nat.cast_one,one_mul] using log)⟩
  constructor
  · constructor
    · intro out trace u mem
      have eo : out = some u := mem
      subst out
      unfold run splitProductRound at trace
      obtain ⟨a,first,second⟩ := Alg.out_andThen.mp trace
      obtain ⟨spec,le⟩ := round answers a (Alg.out_tries first)
      have cert := spec.1.sure _ (Alg.out_tries second) u rfl
      have membership := cert.mem
      change (fun _ : Fin 1 => θ.equivFun.symm u) ∈
        dualModule (directSumOfIdeals (fun _ : Fin 1 => I)) at membership
      rw [dualModule_directSumOfIdeals (fun _ => W.ne 0)] at membership
      refine ⟨mem_directSumOfIdeals.mp membership 0,?_⟩
      have eq : scalarBlockMetric g h = U.T := by
        rw [diag]
        apply Matrix.ext
        intro i j
        change scalarBlockMetric g h i j = (diagonal ![g,h]) i j
        fin_cases i <;> fin_cases j <;> rfl
      rw [← eq]
      simp only [map_sub]
      constructor
      · exact cert.le.1.trans ((scalarBlockMetric_pos gp hp).smul_mono le)
      · exact cert.le.2.trans ((scalarBlockMetric_pos gp hp).smul_mono le)
    · unfold run splitProductRound
      exact Alg.Asks.andThen (pre answers).1.asks.tries (fun a trace =>
        (round answers a (Alg.out_tries trace)).1.1.asks.tries)
  · unfold run splitProductRound
    refine Alg.prob_andThen (Alg.prob_tries (pre gauss.ans).2) (fun out trace => ?_)
    exact Alg.prob_tries (round gauss.ans out (Alg.out_tries trace)).1.2

end SubexponentialFiltration
