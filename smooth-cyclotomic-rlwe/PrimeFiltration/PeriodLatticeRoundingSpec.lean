import PrimeFiltration.PeriodLatticeRoundingProgram
import QL.Prob.Pmf.Tv

namespace PrimeFiltration.OneField
open QL Matrix NumberField Module
open scoped ENNReal

variable {p n r D k : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ F} {A : Fin n → Finset (ZMod p)} [IsTotallyReal F]

set_option maxHeartbeats 900000 in
/-- One written oracle attempt uses a valid query. Every nonfailure
answer is an intrinsic rounding certificate, and every permitted Gaussian
oracle rejects with probability at most one half. -/
theorem writtenLatticeRoundingAlg_spec (hz : IsPrimitiveRoot ζ p)
    (pres : IsPeriodPresentation ζ F θ A) (size : ∀ i, (A i).card = finrank F K)
    (realField : ∀ w : F →+* ℂ, ∃ v : F →+* ℝ, w = Complex.ofRealHom.comp v)
    (hD : 0 < D) {S : NLat F (Fin r)} [S.toHermitianLattice.Full] {a : MForm F (Fin r)}
    (ha : S.IsMajorized a) (E : Fin D → Fin r → Fin n → ℚ)
    (he : IsZBasis (sharpMod S.carrierModule) (fun j u => θ.equivFun.symm (E j u)))
    (a₀ G : Matrix (Fin r) (Fin r) (Fin n → ℚ))
    (ha₀ : a₀.map θ.equivFun.symm = a.φ) (hG : G.map θ.equivFun.symm = a.G)
    (c : Fin r → Fin n → ℚ) (L : Fin k → Fin k → Fin r → ℚ)
    (cap : Matrix (Fin k) (Fin k) (Fin n → ℚ)) {lift : (Fin r → F) →ₗ[F] Matrix (Fin k) (Fin k) F}
    (formula : ∀ u i j, (lift u) i j = ∑ l, (L i j l : F) * u l)
    {B : Matrix (Fin k) (Fin k) F} {ε m : ℝ} (hd : S.RoundingData lift B ε m)
    {ρ : ℚ} (hcap : cap.map θ.equivFun.symm = (ρ : F) • B)
    (hρ : latticeRoundingTheta p (finrank ℚ F) m * Real.sqrt a.s * ε ≤ ρ)
    (answers : AllowedAnswers SamplingAndCoins) :
    let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
    let trial := writtenLatticeRoundingAlg p T E a₀ G c L cap
    trial.Asks answers (OnInstance D) ∧ trial.prob gauss (· = none) ≤ 1/2 ∧
      trial.Sure answers (fun opt => ∀ x, opt = some x →
        S.Rounded lift B ρ (fun j => θ.equivFun.symm (c j)) (fun j => θ.equivFun.symm (x j))) := by
  let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
  let J := writtenLatticeRoundingQuery p T E a₀ G c
  let e (j : Fin D) (u : Fin r) := θ.equivFun.symm (E j u)
  let c' (j : Fin r) := θ.equivFun.symm (c j)
  let W := (latticeRoundingWidth p (finrank ℚ F) : F) • a.G
  let O (y : Fin D → ℤ) := writtenLatticeRoundingOutput T E L cap c y
  let failure : Set (Fin D → ℤ) := {y | O y = none}
  have hN : finrank ℚ F = n := by simpa using Module.finrank_eq_card_basis θ
  have width : (((latticeRoundingWidth p n : ℚ) • G).map θ.equivFun.symm) = W := by
    apply Matrix.ext
    intro i j
    change θ.equivFun.symm ((latticeRoundingWidth p n : ℚ) • G i j) =
      (latticeRoundingWidth p (finrank ℚ F) : F) * a.G i j
    rw [hN, map_smul, Rat.smul_def, Rat.cast_natCast, ← hG]
    rfl
  have query : J = periodInstOn p e a.φ W c' false := by
    unfold J writtenLatticeRoundingQuery
    rw [periodLatticeSampler_eq hz pres size E a₀ _ c false, ha₀, width]
  obtain ⟨positive,tr⟩ := latticeRoundingWidth_valid (p := p) ha
  have valid : J.Valid := query ▸ (valid_periodInstOn hz ha.integral.val ha.integral.totPos
    positive tr he c' false).1
  have lawEq : J.law = (periodInstOn p e a.φ W c' false).law := by
    let fixedLaw (Q : SamplingInstance) (d : Q.D = D) : PMF (Fin D → ℤ) :=
      cast (congrArg (fun m => PMF (Fin m → ℤ)) d) Q.law
    have eq {Q R : SamplingInstance} (dQ : Q.D = D) (dR : R.D = D) (h : Q = R) :
        fixedLaw Q dQ = fixedLaw R dR := by subst R; rfl
    exact eq rfl rfl query
  have accept (y : Fin D → ℤ) :
      periodRoundingAccept T L cap c (periodLatticeAnswer T E y) ↔
        AbsLe (lift (ofCoordsOn e y - c')) ((ρ : F) • B) := by
    have test := periodRoundingAccept_iff hz pres size realField L cap c
      (periodLatticeAnswer T E y) lift formula
    dsimp only at test
    rw [hcap] at test
    change periodRoundingAccept T L cap c _ ↔
      AbsLe (lift ((fun j => θ.equivFun.symm (periodLatticeAnswer T E y j)) - c')) _ at test
    rw [periodLatticeAnswer_eq hz pres size E y] at test
    exact test
  have failureBound : J.law.prob failure ≤ 1/4 := by
    rw [lawEq]
    refine (PMF.pr_mono _ ?_).trans (periodLatticeRounding_reject hz ha he hd hρ c')
    intro y hy
    change writtenLatticeRoundingOutput T E L cap c y = none at hy
    dsimp only [writtenLatticeRoundingOutput] at hy
    split at hy
    · contradiction
    · rename_i rejects
      exact fun pass => rejects ((accept y).2 pass)
  have closeBound (μ : PMF (Fin D → ℤ)) (close : J.Close μ) : μ.prob failure ≤ (1/2 : ℝ) := by
    have near : μ.totalVariation J.law ≤ (1/4 : ℝ) := by
      have eps : J.eps = 1/4 := rfl
      change μ.totalVariation J.law ≤ (J.eps : ℝ) at close
      rw [eps] at close
      simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using close
    exact (PMF.pr_le_add_tv μ J.law failure).trans ((add_le_add failureBound near).trans (by norm_num))
  change (sample J |>.bind fun y => Alg.step [] (O y)).Asks answers (OnInstance D) ∧
    (sample J |>.bind fun y => Alg.step [] (O y)).prob gauss (· = none) ≤ 1/2 ∧ _
  refine ⟨(asks_sample ⟨valid,hD,le_rfl⟩).bind fun _ _ => Alg.Asks.step, ?_, ?_⟩
  · change (sample J).prob gauss (fun y => O y = none) ≤ 1/2
    refine (Alg.prob_ask_le (L := gauss) (q := Sum.inl J) (r := 1/2)
      (P := fun y => O y = none) fun μ hμ => closeBound μ (hμ.1 valid)).trans_eq ?_
    rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat, one_div]
  · intro opt out x accepted
    obtain ⟨y,_,hy⟩ := Alg.out_bind.mp out
    have success := (Alg.out_step.mp hy).symm.trans accepted
    change writtenLatticeRoundingOutput T E L cap c y = some x at success
    dsimp only [writtenLatticeRoundingOutput] at success
    split at success
    · rename_i pass
      have eq := Option.some.inj success
      subst x
      have decoded := periodLatticeAnswer_eq hz pres size E y
      dsimp only at decoded
      rw [decoded]
      exact ⟨he.ofCoordsOn_mem y, (accept y).1 pass⟩
    · contradiction

end PrimeFiltration.OneField
