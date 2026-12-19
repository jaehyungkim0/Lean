import PrimeFiltration.PrimePowerImprovementDraw
import PrimeFiltration.PrimePowerImprovementTail

namespace PrimeFiltration

open QL QL.P01 QL.Shape QL.Square QL.Descent Matrix NumberField Module OneField
open scoped ENNReal

variable {p a n r u δ g j Θ : ℕ} [hp : Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p ^ (a+1)} ℚ K] {ζ : K} {E : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ E} {A : Fin n → Finset (ZMod (p ^ (a+1)))}
    {T : Fin n → Fin n → Fin n → ℚ} [IsTotallyReal E] [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]

set_option maxHeartbeats 2500000 in
/-- Transport an event through the written draw while counting the sampling
error once for the union with rejection. -/
theorem primePowerImprovementDraw_event (hz : IsPrimitiveRoot ζ (p ^ (a+1))) (odd : 2 < p)
    (pres : IsPrimePowerPeriodPresentation ζ E θ A) (traceData : PrimePowerRealTraceData p a θ)
    (hT : IsMultiplicationTable θ T)
    (x : WrittenLattice n δ) (U : LatData E (Fin δ)) (hx : IsEncodingOf θ x U.lat)
    (v₀ : Place E) (hg : g ∈ Set.Ioo 0 δ) (hj : 2 ≤ j)
    (e : Fin r ≃ SST ((2*j) • ω δ g)) (f : Fin u ≃ SST (j • ω δ g))
    (q G : WrittenCovariance (n := n) (r := r)) (χ : Fin r → Fin n → ℚ)
    {s : ℚ} (hs : 0 < s) (hΘ : 0 < Θ)
    (large : 2048*((primePowerWrittenTraceDenominator T*p^2 : ℕ) : ℝ)*(finrank ℚ E : ℝ)^2 ≤ 9 * (Θ : ℝ))
    (tailBudget : let C := calculus U hg j
      2^(2*C.t) * Real.log (80*(finrank ℚ E : ℝ)*C.nZ) *
        (128*((primePowerWrittenTraceDenominator T*p^2 : ℕ) : ℝ)*(finrank ℚ E : ℝ)^2) ≤ Θ)
    (quadric : PeriodQuadricResult (calculus U hg j) Θ (periodQuadricLevel Θ s) (periodQuadricCenterScale Θ s)
      (fun t => θ.equivFun.symm (χ (e.symm t))) (decodeTableauForm θ e q) (decodeTableauForm θ e G))
    (Bad : WrittenImprovementSample n r → Prop)
    (rawBad : (SST ((2*j) • ω δ g) → E) → Prop) (bnd : ℝ)
    (rare : let C := calculus U hg j
      let G₀ := decodeTableauForm θ e G
      let q₀ := decodeTableauForm θ e q
      let χ₀ := fun i => θ.equivFun.symm (χ (e.symm i))
      ∀ b : Fin (r*n) → SST ((2*j) • ω δ g) → E,
        IsZBasis (sharpMod C.L.carrierModule) b →
        (primePowerInstOn (primePowerWrittenTraceDenominator T*p^2) b (q₀ + sqf χ₀) (primePowerShearWidth (primePowerWrittenTraceDenominator T*p^2) G₀ χ₀) 0 true).law.prob
          {y | rawBad (ofCoordsOn b y)} ≤ bnd)
    (transfer : let G₀ := decodeTableauForm θ e G
      let χ₀ := fun i => θ.equivFun.symm (χ (e.symm i))
      let P := primePowerShearBase (primePowerWrittenTraceDenominator T*p^2) G₀
      ∀ (S : WrittenImprovementSample n r) (ξ : SST ((2*j) • ω δ g) → E) (a : E), IsIntegral ℤ a →
        (fun i => θ.equivFun.symm (S.1 (e.symm i))) = ξ - a • χ₀ →
        TotLe (((2/3 : ℚ) : E) • RankTwo.gram ((Θ^11 : ℕ) : ℚ)
          ((ξ-a • χ₀) ⬝ᵥ axis P χ₀))
          (RankTwo.gram ((Θ^11 : ℕ) : ℚ) (θ.equivFun.symm S.2.2)) →
        Bad S → rawBad ξ) :
    (primePowerImprovementDraw p (p^(a+1)) Θ T x e f s q G χ).prob gauss
      (fun out => ∀ S ∈ out, Bad S) ≤ ENNReal.ofReal (1/16+bnd+1/8) := by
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
  let B : Set (Fin (r*n) → ℤ) := {y | ∀ S ∈ O y, Bad S}
  have subset : B ⊆ {y | O y = none} ∪ {y | rawBad (ofCoordsOn b y)} := by
    intro y yBad
    change ∀ S ∈ O y, Bad S at yBad
    by_cases pass : periodRoundingAccept T (rationalTableauFlagLift e f) (ρ • H) 0 (F y).2.1
    · right
      have success : O y = some (F y) := by
        dsimp only [O, primePowerImprovementDrawOutput]
        exact ite_eq_left pass
      obtain ⟨⟨a, integral, red⟩, _, _, lo, _⟩ := redSpec y
      change (fun i => θ.equivFun.symm (F y |>.1 i)) = _ at red
      rw [sampleEq y, chiEq] at red
      have red' : decode (F y).1 = ofCoordsOn b y - a • χ₀ := by
        have eq := congrArg (fun k => k ∘ e.symm) red
        change decode (F y).1 = (ofCoordsOn b y - a • χ₀) ∘ e ∘ e.symm at eq
        simpa only [Function.comp_assoc, e.self_comp_symm, Function.comp_id] using eq
      have axis₁ : axis (P.submatrix e e) (fun i => θ.equivFun.symm (χ i)) = axis P χ₀ ∘ e := by
        rw [chiEq, periodAxis_reindex]
      have dotEq : (fun i => θ.equivFun.symm (F y |>.1 i)) ⬝ᵥ
          axis (P.submatrix e e) (fun i => θ.equivFun.symm (χ i)) =
          (ofCoordsOn b y - a • χ₀) ⬝ᵥ axis P χ₀ := by
        rw [red, axis₁]
        change ((ofCoordsOn b y - a • χ₀) ∘ e) ⬝ᵥ (axis P χ₀ ∘ e) = _
        exact periodDot_reindex e _ _
      change TotLe (((2/3 : ℚ) : E) • RankTwo.gram (R : ℚ)
        ((fun i => θ.equivFun.symm (F y |>.1 i)) ⬝ᵥ
          axis (P.submatrix e e) (fun i => θ.equivFun.symm (χ i))))
          (RankTwo.gram (R : ℚ) (θ.equivFun.symm (F y).2.2)) at lo
      rw [dotEq] at lo
      exact transfer (F y) (ofCoordsOn b y) a integral red' lo (yBad _ (by simp [success]))
    · left
      change O y = none
      dsimp only [O, primePowerImprovementDrawOutput]
      exact ite_eq_right pass
  have ideal : J.law.prob B ≤ 1/16+bnd :=
    (PMF.pr_mono _ subset).trans ((PMF.pr_union_le _ _ _).trans
      (add_le_add failureBound (lawEq.symm ▸ rare b hBasis)))
  have closeBound (μ : PMF (Fin (r*n) → ℤ)) (close : J.Close μ) :
      μ.prob B ≤ 1/16+bnd+1/8 := by
    have eps : J.eps = 1/8 := rfl
    have near : μ.totalVariation J.law ≤ (1/8 : ℝ) := by
      change μ.totalVariation J.law ≤ (J.eps : ℝ) at close
      rw [eps] at close
      simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using close
    exact (PMF.pr_le_add_tv μ J.law _).trans (add_le_add ideal near)
  dsimp only [primePowerImprovementDraw]
  change (sample J).prob gauss B ≤ _
  exact Alg.prob_ask_le (L := gauss) (q := Sum.inl J) (P := B) fun μ hμ =>
    closeBound μ (hμ.1 Jvalid)

end PrimeFiltration
