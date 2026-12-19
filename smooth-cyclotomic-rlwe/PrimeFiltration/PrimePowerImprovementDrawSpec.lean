import PrimeFiltration.PrimePowerImprovementDraw
import PrimeFiltration.PrimePowerImprovementTail

namespace PrimeFiltration

open QL QL.P01 QL.Shape QL.Square QL.Descent Matrix NumberField Module OneField
open scoped ENNReal

variable {p a n r u δ g j Θ D : ℕ} [hp : Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p ^ (a+1)} ℚ K] {ζ : K} {E : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ E} {A : Fin n → Finset (ZMod (p ^ (a+1)))}
    {T : Fin n → Fin n → Fin n → ℚ} [IsTotallyReal E] [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]

set_option maxHeartbeats 2200000 in
/-- The written bounded sampler certifies its accepted reduction and has
rejection probability at most 3/16 for the eighth-error Gaussian oracle. -/
theorem primePowerImprovementDraw_spec (hz : IsPrimitiveRoot ζ (p ^ (a+1))) (odd : 2 < p)
    (pres : IsPrimePowerPeriodPresentation ζ E θ A) (traceData : PrimePowerRealTraceData p a θ)
    (hT : IsMultiplicationTable θ T)
    (x : WrittenLattice n δ) (U : LatData E (Fin δ)) (hx : IsEncodingOf θ x U.lat)
    (v₀ : Place E) (hg : g ∈ Set.Ioo 0 δ) (hj : 2 ≤ j) (bound : r*n ≤ D)
    (e : Fin r ≃ SST ((2*j) • ω δ g)) (f : Fin u ≃ SST (j • ω δ g))
    (q G : WrittenCovariance (n := n) (r := r)) (χ : Fin r → Fin n → ℚ)
    {s : ℚ} (hs : 0 < s) (hΘ : 0 < Θ)
    (large : 2048*((primePowerWrittenTraceDenominator T*p^2 : ℕ) : ℝ)*(finrank ℚ E : ℝ)^2 ≤ 9 * (Θ : ℝ))
    (tailBudget : let C := calculus U hg j
      2^(2*C.t) * Real.log (80*(finrank ℚ E : ℝ)*C.nZ) *
        (128*((primePowerWrittenTraceDenominator T*p^2 : ℕ) : ℝ)*(finrank ℚ E : ℝ)^2) ≤ Θ)
    (quadric : PeriodQuadricResult (calculus U hg j) Θ (periodQuadricLevel Θ s) (periodQuadricCenterScale Θ s)
      (fun t => θ.equivFun.symm (χ (e.symm t))) (decodeTableauForm θ e q) (decodeTableauForm θ e G))
    (answers : AllowedAnswers SamplingAndCoins) :
    let C := calculus U hg j
    let scale := primePowerWrittenTraceDenominator T*p^2
    let trial := primePowerImprovementDraw p (p ^ (a+1)) Θ T x e f s q G χ
    let χ₀ := fun i => θ.equivFun.symm (χ (e.symm i))
    let P := primePowerShearBase scale (decodeTableauForm θ e G)
    trial.Abides answers (OnInstance D) (fun out => ∀ z ∈ out,
      let ξ := fun i => θ.equivFun.symm (z.1 (e.symm i))
      let t := ξ ⬝ᵥ axis P χ₀
      let t' := θ.equivFun.symm z.2.2
      ξ ∈ dualModule C.L.carrierModule ∧
        (fun i => θ.equivFun.symm (z.2.1 (e.symm i))) = circ P χ₀ ξ ∧
        AbsLe (C.lift₀ (circ P χ₀ ξ)) (((((Θ : ℚ) * periodQuadricRoot Θ s) : ℚ) : E) • C.L'.T) ∧
        TotLe (((2/3 : ℚ) : E) • RankTwo.gram ((Θ^11 : ℕ) : ℚ) t) (RankTwo.gram ((Θ^11 : ℕ) : ℚ) t') ∧
        TotLe (RankTwo.gram ((Θ^11 : ℕ) : ℚ) t') (((3/2 : ℚ) : E) • RankTwo.gram ((Θ^11 : ℕ) : ℚ) t)) ∧
      trial.prob gauss (· = none) ≤ 3/16 := by
  classical
  let m := p^(a+1)
  let : NeZero m := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  let scale := primePowerWrittenTraceDenominator T*p^2
  obtain ⟨B, hB⟩ := pres.2.1
  have clear := primePowerTraceDenominator_spec traceData B hB
  rw [← primePowerWrittenTraceDenominator_eq hT traceData] at clear
  have scalePos : 0 < scale := Nat.mul_pos clear.1 (pow_pos hp.out.pos _)
  have hOne := primePowerUnitRow_eq hT traceData
  let C := calculus U hg j
  let χ₀ := fun t => θ.equivFun.symm (χ (e.symm t))
  let q₀ := decodeTableauForm θ e q
  let G₀ := decodeTableauForm θ e G
  let P := primePowerShearBase scale G₀
  let Z := writtenSharpLatticeBasis (writtenSharpLatticeRows T (primePowerSharpRows T)
    (primePowerWrittenWeylLattice T x ((2*j) • ω δ g) e))
  let b₁ (a : Fin (r*n)) (i : Fin r) := θ.equivFun.symm (Z a i)
  let b (a : Fin (r*n)) := b₁ a ∘ e.symm
  let J := primePowerImprovementQuery p T x e q G χ
  let J₀ := primePowerInstOn scale b (q₀ + sqf χ₀) (primePowerShearWidth scale G₀ χ₀) 0 true
  let u₁ := (primePowerWrittenShear scale T q G χ).2.2
  let ρ := (Θ : ℚ) * periodQuadricRoot Θ s
  let H := primePowerWrittenWeylMetric T x.2 (j • ω δ g) f
  let R := Θ^11
  let F (y : Fin (r*n) → ℤ) :=
    writtenImprovementReduction m (R : ℚ) T χ u₁ (primePowerLatticeAnswer T Z y)
  let O (y : Fin (r*n) → ℤ) :=
    primePowerImprovementDrawOutput m (R : ℚ) T Z (rationalTableauFlagLift e f) (ρ • H) χ u₁ y
  let decode (w : Fin r → Fin n → ℚ) (i : SST ((2*j) • ω δ g)) := θ.equivFun.symm (w (e.symm i))
  have valid := valid_calculus U hg j hj
  obtain ⟨Jvalid, hD, _, query, basis⟩ := primePowerImprovementQuery_valid hT hz odd traceData B hB x U hx v₀
    hg hj e q G χ hs hΘ large quadric
  change J = J₀ at query
  have lawEq : J.law = J₀.law := by
    let fixed (Q : QL.SamplingInstance) (d : Q.D = r*n) : PMF (Fin (r*n) → ℤ) :=
      cast (congrArg (fun m => PMF (Fin m → ℤ)) d) Q.law
    have eq {Q S : QL.SamplingInstance} (dq : Q.D = r*n) (ds : S.D = r*n) (h : Q = S) :
        fixed Q dq = fixed S ds := by subst S; rfl
    exact eq rfl rfl query
  obtain ⟨nz, _, _⟩ := primePowerQuadricShear_valid valid scalePos hΘ hs large quadric
  have gEq : G.map θ.equivFun.symm = G₀.submatrix e e := by
    ext i j
    simp only [G₀, decodeTableauForm, Matrix.map_apply, Matrix.submatrix_apply, e.symm_apply_apply]
  have chiEq : (fun i => θ.equivFun.symm (χ i)) = χ₀ ∘ e := by
    funext i
    simp only [χ₀, Function.comp_apply, e.symm_apply_apply]
  have gPos : ((G.map θ.equivFun.symm).map v₀).PosDef := by
    rw [gEq]
    exact (quadric.trace.pos v₀).submatrix e.injective
  have nz₁ : (fun i => θ.equivFun.symm (χ i)) ≠ 0 := by
    rw [chiEq]
    intro eq
    apply nz
    funext i
    have h := congrFun eq (e.symm i)
    change χ₀ (e (e.symm i)) = 0 at h
    rwa [e.apply_symm_apply] at h
  have baseEq : primePowerShearBase scale (G.map θ.equivFun.symm) = P.submatrix e e := by rw [gEq]; rfl
  have hbase : (((P.submatrix e e).map v₀)).PosDef := by
    rw [← baseEq, primePowerShearBase_map]
    exact gPos.smul (by have := finrank_pos (R := ℚ) (M := E); positivity)
  have axisEq : (fun i => θ.equivFun.symm (u₁ i)) =
      axis (P.submatrix e e) (fun i => θ.equivFun.symm (χ i)) := by
    have h := (primePowerWrittenShear_eq hT scalePos hOne q G χ v₀ gPos nz₁).2.2
    rwa [baseEq] at h
  have sampleEq (y : Fin (r*n) → ℤ) :
      (fun i => θ.equivFun.symm (primePowerLatticeAnswer T Z y i)) = ofCoordsOn b y ∘ e := by
    have h := primePowerLatticeAnswer_eq hT hOne Z y
    rw [h, ← periodOfCoordsOn_unreindex e b₁]
    simp only [Function.comp_assoc, e.symm_comp_self, Function.comp_id]
    rfl
  have redSpec (y : Fin (r*n) → ℤ) :=
    primePowerImprovementReduction_spec hT hz pres B hB hbase χ u₁ (primePowerLatticeAnswer T Z y) nz₁ axisEq
      (pow_pos hΘ 11)
  have projected (y : Fin (r*n) → ℤ) : decode (F y).2.1 = circ P χ₀ (ofCoordsOn b y) := by
    have h := (redSpec y).2.1
    rw [sampleEq y, chiEq, periodCirc_reindex] at h
    change (fun i => θ.equivFun.symm (F y |>.2.1 i)) = _ at h
    have eq := congrArg (fun a => a ∘ e.symm) h
    change decode (F y).2.1 = (circ P χ₀ (ofCoordsOn b y) ∘ e) ∘ e.symm at eq
    simpa only [Function.comp_assoc, e.self_comp_symm, Function.comp_id] using eq
  have accept (y : Fin (r*n) → ℤ) :
      periodRoundingAccept T (rationalTableauFlagLift e f) (ρ • H) 0 (F y).2.1 ↔
        AbsLe (C.lift₀ (circ P χ₀ (ofCoordsOn b y))) ((ρ : E) • C.L'.T) := by
    have h := primePowerImprovementDrawTest_iff hT hOne x U hx v₀ hg e f ρ (F y).2.1
    dsimp only at h
    change _ ↔ AbsLe (C.lift₀ (decode (F y).2.1)) ((ρ : E) • C.L'.T) at h
    rwa [projected] at h
  have hBasis : IsZBasis (sharpMod C.L.carrierModule) b := basis
  have failureBound : J.law.prob {y | O y = none} ≤ 1/16 := by
    rw [lawEq]
    refine (PMF.pr_mono _ ?_).trans (primePowerImprovementTail_reject hz (by omega) clear.1 clear.2.2 valid hΘ hs quadric large tailBudget hBasis)
    intro y failure pass
    change O y = none at failure
    dsimp only [O, primePowerImprovementDrawOutput] at failure
    rw [ite_eq_left ((accept y).2 pass)] at failure
    contradiction
  have closeBound (μ : PMF (Fin (r*n) → ℤ)) (close : J.Close μ) :
      μ.prob {y | O y = none} ≤ (3/16 : ℝ) := by
    have eps : J.eps = 1/8 := rfl
    have near : μ.totalVariation J.law ≤ (1/8 : ℝ) := by
      change μ.totalVariation J.law ≤ (J.eps : ℝ) at close
      rw [eps] at close
      simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using close
    exact (PMF.pr_le_add_tv μ J.law _).trans ((add_le_add failureBound near).trans (by norm_num))
  have dimension : 0 < J.D := by
    rw [hD]
    have hn : 0 < n := by
      rw [← Fintype.card_fin n, ← Module.finrank_eq_card_basis θ]
      exact finrank_pos
    exact Nat.mul_pos (e.symm (ssTop _)).pos hn
  dsimp only [primePowerImprovementDraw]
  refine ⟨⟨?_, ((asks_sample ⟨Jvalid,dimension,le_rfl⟩).bind fun _ _ => Alg.Asks.step).mono
    (OnInstance.mono bound)⟩, ?_⟩
  · intro out hOut z hz'
    obtain ⟨y, _, hy⟩ := Alg.out_bind.mp hOut
    have success := (Alg.out_step.mp hy).symm.trans (Option.mem_def.mp hz')
    change O y = some z at success
    dsimp only [O, primePowerImprovementDrawOutput] at success
    split at success
    · rename_i passed
      have eq : F y = z := Option.some.inj success
      subst z
      have h := redSpec y
      dsimp only at h
      obtain ⟨⟨a, aInt, hred⟩, _, inv, gram⟩ := h
      let ξ := decode (F y).1
      have redEq : ξ = ofCoordsOn b y - a • χ₀ := by
        change (fun i => θ.equivFun.symm (F y |>.1 i)) = _ at hred
        rw [sampleEq y, chiEq] at hred
        have hh := congrArg (fun k => k ∘ e.symm) hred
        change ξ = (ofCoordsOn b y - a • χ₀) ∘ e ∘ e.symm at hh
        simpa only [Function.comp_assoc, e.self_comp_symm, Function.comp_id] using hh
      have dual : ξ ∈ dualModule C.L.carrierModule := by
        rw [redEq]
        exact sub_mem (hBasis.ofCoordsOn_mem y)
          (Submodule.smul_mem _ (⟨a, aInt⟩ : 𝓞 E) quadric.functional)
      have ξe : (fun i => θ.equivFun.symm (F y |>.1 i)) = ξ ∘ e := by
        funext i
        simp only [ξ, decode, Function.comp_apply, e.symm_apply_apply]
      change circ (P.submatrix e e) (fun i => θ.equivFun.symm (χ i))
        (fun i => θ.equivFun.symm (F y |>.1 i)) =
        circ (P.submatrix e e) (fun i => θ.equivFun.symm (χ i))
          (fun i => θ.equivFun.symm (primePowerLatticeAnswer T Z y i)) at inv
      rw [ξe, sampleEq y, chiEq, periodCirc_reindex, periodCirc_reindex] at inv
      have inv₀ : circ P χ₀ ξ = circ P χ₀ (ofCoordsOn b y) :=
        e.surjective.injective_comp_right inv
      change _ ∧ decode (F y).2.1 = circ P χ₀ ξ ∧ _ ∧ _
      refine ⟨dual, (projected y).trans inv₀.symm, ?_, ?_⟩
      · rw [inv₀]
        exact (accept y).1 passed
      · have axis₁ : axis (P.submatrix e e) (fun i => θ.equivFun.symm (χ i)) = axis P χ₀ ∘ e := by
          rw [chiEq, periodAxis_reindex]
        have dotEq : (fun i => θ.equivFun.symm (F y |>.1 i)) ⬝ᵥ
            axis (P.submatrix e e) (fun i => θ.equivFun.symm (χ i)) = ξ ⬝ᵥ axis P χ₀ := by
          rw [ξe, axis₁, periodDot_reindex]
        let t₁ := (fun i => θ.equivFun.symm ((F y).1 i)) ⬝ᵥ
          axis (P.submatrix e e) (fun i => θ.equivFun.symm (χ i))
        let t₂ := θ.equivFun.symm (F y).2.2
        change TotLe (((2/3 : ℚ) : E) • RankTwo.gram (R : ℚ) t₁) (RankTwo.gram (R : ℚ) t₂) ∧
          TotLe (RankTwo.gram (R : ℚ) t₂) (((3/2 : ℚ) : E) • RankTwo.gram (R : ℚ) t₁) at gram
        change t₁ = _ at dotEq
        rwa [dotEq] at gram
    · contradiction
  · change (sample J).prob gauss (fun y => O y = none) ≤ 3/16
    refine (Alg.prob_ask_le (L := gauss) (q := Sum.inl J) (r := 3/16)
      (P := fun y => O y = none) fun μ hμ => closeBound μ (hμ.1 Jvalid)).trans_eq ?_
    norm_num [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 16)]

end PrimeFiltration
