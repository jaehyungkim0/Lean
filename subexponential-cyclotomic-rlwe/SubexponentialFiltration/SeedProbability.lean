import SubexponentialFiltration.SeedCalibration
import SubexponentialFiltration.SeedDegrees
import SubexponentialFiltration.SeedSplitSpec
import SubexponentialFiltration.SeedUnpull

namespace SubexponentialFiltration

open QL QL.P01 PrimeFiltration OneField RankOne Matrix Module NumberField
open scoped ENNReal

set_option maxHeartbeats 3500000 in
theorem classicalPlaneSeed_probability {m n k tries : ℕ} [NeZero m] [SphereFacts]
    {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {m} ℚ K]
    {ζ : K} {F : IntermediateField ℚ K} [IsTotallyReal F]
    {θ : Basis (Fin (n+1)) ℚ F} {T : Fin (n+1) → Fin (n+1) → Fin (n+1) → ℚ}
    (root : IsPrimitiveRoot ζ m) (B : Basis (Fin (n+1)) ℤ (𝓞 F)) (hB : ∀ i, (B i : F) = θ i)
    (hT : IsMultiplicationTable θ T) (one : Fin (n+1) → ℚ) (hOne : θ.equivFun.symm one = 1)
    (x : WrittenLattice (n+1) 2) (U : LatData F (Fin 2)) (hx : IsEncodingOf θ x U.lat)
    (v₀ : Place F) {X : ℚ} (hX : 1 ≤ X) (degree : U.lat.deg ≤ 0)
    (promise : ∀ W : U.lat.Saturated, moduleRank W.1 = 1 →
      U.lat.metric.degree W.1 ≤ Real.log (X : ℝ)/2) :
    (classicalPlaneSeed m k tries T one (seedApproxFactor (n+1) m k : ℚ) (x,X)).prob
      gauss (· = none) ≤ 6*(1/2 : ℝ≥0∞)^tries := by
  classical
  let A : ℕ := seedApproxFactor (n+1) m k
  let Ck := blockAmplitude (2*(n+1)) k
  let width : ℝ := √(2*(m : ℝ)) * Ck
  let G := classicalPlaneVector k T (periodParentRows x) x.2
  let v (i : Fin 2) := θ.equivFun.symm (G i)
  let R := planeSplit T one x G
  obtain ⟨rows,hr⟩ := writtenParentRows_basis x hx
  have degF : finrank ℚ F = n+1 := by rw [finrank_eq_card_basis θ,Fintype.card_fin]
  have dim : 2*(n+1) = 2*finrank ℚ F := by rw [degF]
  obtain ⟨vm,vn,lower⟩ := classicalPlaneVector_spec_of_dim (k := k) root hT U.lat U.lat.rk_fin
    dim rows (periodParentRows x) (fun i j => (hr i j).symm) x.2 hx.2.2
  obtain ⟨inj,V,pull,hR,col⟩ := planeSplit_spec hT B hB one hOne x U.lat hx G vn
  let P := R.1.map θ.equivFun.symm
  have c0 : P.col 0 = v := col
  have rank := U.lat.rk_line (U.lat.mem_span v) vn
  have lineD := seedFirstAxis_transport V U.lat P inj pull
  rw [c0] at lineD
  have lmax : seedScalarDegree (V.ideal 0) (V.T 0 0) ≤ Real.log (X : ℝ)/2 :=
    lineD ▸ promise (U.lat.line v) rank
  have hBig : (1 : ℝ) ≤ width := by
    have pp : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast NeZero.pos m
    have aa : (1 : ℝ) ≤ √(2*(m : ℝ)) := Real.one_le_sqrt.mpr (by linarith)
    have bb : (1 : ℝ) ≤ Ck := by
      have p : 0 < Ck := by dsimp [Ck,blockAmplitude]; split <;> positivity
      exact_mod_cast p
    exact one_le_mul_of_one_le_of_one_le aa bb
  have lmin : U.lat.deg/2 - Real.log width ≤ seedScalarDegree (V.ideal 0) (V.T 0 0) := by
    rw [← lineD]
    apply le_trans _ lower
    apply sub_le_sub_left
    apply Real.log_le_log
    · split <;> positivity
    · exact mul_le_mul_of_nonneg_left
        (blockAmplitude_ge (2*(n+1)) k (by positivity)) (by positivity)
  have sameDegree : V.lat.deg = U.lat.deg := by
    rw [pull,U.lat.deg_pull inj]
    have unit : IsUnit P.det := (isUnit_iff_isUnit_det P).mp (mulVec_injective_iff_isUnit.mp inj)
    have ran : LinearMap.range P.mulVecLin = ⊤ := LinearMap.range_eq_top.mpr (fun y =>
      ⟨P⁻¹ *ᵥ y, by rw [mulVecLin_apply,mulVec_mulVec,mul_nonsing_inv _ unit,one_mulVec]⟩)
    rw [ran,show U.lat.intersection ⊤ = U.lat.carrierModule from inf_top_eq _]
  have total := sameDegree.symm.trans (seedTotalDegree hT R.2 V hR v₀)
  let D := Real.log (X : ℝ)/2 + Real.log width
  let S := 2*m*Ck^2
  have sq : width^2 = S := by
    dsimp [width,S]
    push_cast
    rw [mul_pow,Real.sq_sqrt (by positivity)]
  obtain ⟨bd0,bd1,expo⟩ := seedSplitDegree_cap hX degree total lmin lmax hBig sq.le
  let rho : ℚ := (A : ℚ)*X/8
  let sigma : ℚ := (A : ℚ)*X/2
  have X0 := (zero_lt_one.trans_le hX).le
  obtain ⟨A4,A8⟩ := seedApproxFactor_bounds (n+1) m k
  have A8Q : (8 : ℚ)*seedRoundAllowance (n+1) m*S ≤ A := by exact_mod_cast A8
  have budget {s : ℚ} (hs : 0 < s) (log : Real.log (s : ℝ) ≤ 4*D+1+
      2*Real.log (320*(((n+1)*m : ℕ) : ℝ)*(n+1 : ℕ)*√(periodRootLog (n+1) : ℝ))) :
      periodRootTolerance ((n+1)*m) (n+1) s ≤ rho := by
    have expD : Real.exp (2*D) ≤ ((X*(S : ℚ) : ℚ) : ℝ) := by
      push_cast
      exact expo
    refine (seedRoundTolerance_le (Nat.succ_pos n) (NeZero.pos m) hs expD
      (by linarith only [log])).trans ?_
    dsimp [rho]
    apply (le_div_iff₀ (show (0 : ℚ) < 8 by norm_num)).mpr
    calc
      _ = (8*(seedRoundAllowance (n+1) m : ℚ)*S)*X := by ring
      _ ≤ A*X := mul_le_mul_of_nonneg_right A8Q X0
  have spec := seedSplitRound_spec (tries := tries) root B hB hT one hOne R.2 V hR v₀
    (sigma := sigma) (rho := rho) bd0 bd1 budget gauss.ans
  have low : (1/3 : ℚ) ≤ sigma-2*rho := by
    have A4Q : (4 : ℚ) ≤ A := by exact_mod_cast A4
    dsimp [sigma,rho]
    nlinarith only [mul_le_mul_of_nonneg_right A4Q X0,hX]
  have hi : sigma+2*rho ≤ (A : ℚ)*X := by
    have nonneg : (0 : ℚ) ≤ (A : ℚ)*X := by positivity
    dsimp [sigma,rho]
    linarith only [nonneg]
  change ((seedSplitRound m tries T one R.2 sigma).andThen fun f =>
    guardGeneralForm T x A X (some (tableFormUnpull T R.1 f))).prob gauss (· = none) ≤ _
  refine le_trans (Alg.prob_andThen spec.2 (r' := 0) fun f trace => ?_) (add_zero _).le
  obtain ⟨int,l,u⟩ := spec.1 _ trace f rfl
  have ok := seedUnpull_accept hT B hB x U hx v₀ R.1 f V inj pull low hi int l u
  unfold guardGeneralForm
  have result : (some (tableFormUnpull T R.1 f)).filter
      (fun h => decide (generalFormAccept T x A X h)) = some (tableFormUnpull T R.1 f) := by simp [ok]
  rw [result]
  exact (Alg.prob_eq_zero (.step (by simp))).le

end SubexponentialFiltration
