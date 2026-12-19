import PrimeFiltration.PrimePowerImprovementDraw
import PrimeFiltration.PeriodLatticeRoundingSpec

namespace PrimeFiltration

open QL Matrix NumberField Module OneField
open scoped ENNReal MatrixOrder

/-- The query for one rounding attempt on a written majorant. -/
def primePowerLatticeRoundingQuery {n r D : ℕ} (p : ℕ) (T : Fin n → Fin n → Fin n → ℚ)
    (E : Fin D → Fin r → Fin n → ℚ) (a G : Matrix (Fin r) (Fin r) (Fin n → ℚ))
    (c : Fin r → Fin n → ℚ) : SamplingInstance :=
  let t := primePowerWrittenTraceDenominator T
  primePowerLatticeSampler (t*p^2) T E a ((latticeRoundingWidth (t*p) n : ℚ) • G) c false

/-- Decode the sample and apply the exact written acceptance test. -/
noncomputable def primePowerLatticeRoundingOutput {n r D k : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (E : Fin D → Fin r → Fin n → ℚ) (L : Fin k → Fin k → Fin r → ℚ)
    (cap : Matrix (Fin k) (Fin k) (Fin n → ℚ)) (c : Fin r → Fin n → ℚ) (y : Fin D → ℤ) :
    Option (Fin r → Fin n → ℚ) := by
  classical
  exact let x := primePowerLatticeAnswer T E y
    if periodRoundingAccept T L cap c x then some x else none

/-- A bounded attempt using one Gaussian-oracle call. -/
noncomputable def primePowerLatticeRoundingAlg {n r D k : ℕ} (p : ℕ)
    (T : Fin n → Fin n → Fin n → ℚ) (E : Fin D → Fin r → Fin n → ℚ)
    (a G : Matrix (Fin r) (Fin r) (Fin n → ℚ)) (c : Fin r → Fin n → ℚ)
    (L : Fin k → Fin k → Fin r → ℚ) (cap : Matrix (Fin k) (Fin k) (Fin n → ℚ)) :
    Alg SamplingAndCoins (Option (Fin r → Fin n → ℚ)) :=
  (sample (primePowerLatticeRoundingQuery p T E a G c)).bind fun y =>
    Alg.step [] (primePowerLatticeRoundingOutput T E L cap c y)

theorem primePowerLatticeRoundingQuery_poly {Γ : Ctx} {n r D p : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {E : ∀ i, Fin (D i) → Fin (r i) → Fin (n i) → ℚ}
    {a G : ∀ i, Matrix (Fin (r i)) (Fin (r i)) (Fin (n i) → ℚ)}
    {c : ∀ i, Fin (r i) → Fin (n i) → ℚ}
    (hn : PolyU Γ n) (hr : PolyU Γ r) (hD : PolyU Γ D) (hp : Poly Γ p) (hT : Poly Γ T)
    (hE : Poly Γ E) (ha : Poly Γ a) (hG : Poly Γ G) (hc : Poly Γ c) :
    Poly Γ fun i => primePowerLatticeRoundingQuery (p i) (T i) (E i) (a i) (G i) (c i) := by
  have t := primePowerWrittenTraceDenominator_poly hn hT
  have wide := t.nat_mul hp
  have coeff : Poly Γ fun i => (latticeRoundingWidth (primePowerWrittenTraceDenominator (T i)*p i) (n i) : ℚ) := by
    unfold latticeRoundingWidth
    exact (((Poly.const 64).nat_mul (wide.nat_pow (Poly.un_const 2))).nat_mul hn.toPoly).rat_natCast
  have width : Poly Γ fun i => (latticeRoundingWidth (primePowerWrittenTraceDenominator (T i)*p i) (n i) : ℚ) • G i := by
    apply Poly.lam (PolyEnum.fin hr)
    apply Poly.lam (PolyEnum.fin hr).weaken
    apply Poly.lam (PolyEnum.fin hn).weaken.weaken
    simp only [Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
    exact coeff.weaken.weaken.weaken.rat_mul
      (((hG.weaken.weaken.weaken.app Poly.var.weaken.weaken).app Poly.var.weaken).app Poly.var)
  exact primePowerLatticeSampler_poly hn hr hD (t.nat_mul (hp.nat_pow (Poly.un_const 2))) hT hE ha width hc (Poly.const false)

theorem primePowerLatticeRoundingOutput_poly {Γ : Ctx} {n r D k : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {E : ∀ i, Fin (D i) → Fin (r i) → Fin (n i) → ℚ}
    {L : ∀ i, Fin (k i) → Fin (k i) → Fin (r i) → ℚ}
    {cap : ∀ i, Matrix (Fin (k i)) (Fin (k i)) (Fin (n i) → ℚ)}
    {c : ∀ i, Fin (r i) → Fin (n i) → ℚ} {y : ∀ i, Fin (D i) → ℤ}
    (hn : PolyU Γ n) (hr : PolyU Γ r) (hD : PolyU Γ D) (hk : PolyU Γ k) (hT : Poly Γ T)
    (hE : Poly Γ E) (hL : Poly Γ L) (hcap : Poly Γ cap) (hc : Poly Γ c) (hy : Poly Γ y) :
    Poly Γ fun i => primePowerLatticeRoundingOutput (T i) (E i) (L i) (cap i) (c i) (y i) := by
  classical
  have answer := primePowerLatticeAnswer_poly hn hr hD hT hE hy
  exact Poly.ite' (periodRoundingAccept_poly hn hr hk hT hL hcap hc answer) answer.some Poly.none

theorem primePowerLatticeRoundingAlg_feas {Γ : Ctx} {n r D k p : Γ.ι → ℕ} (cs : ℕ)
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {E : ∀ i, Fin (D i) → Fin (r i) → Fin (n i) → ℚ}
    {a G : ∀ i, Matrix (Fin (r i)) (Fin (r i)) (Fin (n i) → ℚ)}
    {c : ∀ i, Fin (r i) → Fin (n i) → ℚ}
    {L : ∀ i, Fin (k i) → Fin (k i) → Fin (r i) → ℚ}
    {cap : ∀ i, Matrix (Fin (k i)) (Fin (k i)) (Fin (n i) → ℚ)}
    (hn : PolyU Γ n) (hr : PolyU Γ r) (hD : PolyU Γ D) (hk : PolyU Γ k)
    (hp : Poly Γ p) (hT : Poly Γ T) (hE : Poly Γ E) (ha : Poly Γ a) (hG : Poly Γ G)
    (hc : Poly Γ c) (hL : Poly Γ L) (hcap : Poly Γ cap) :
    Feas Γ (fun _ => baseAns cs) fun i =>
      primePowerLatticeRoundingAlg (p i) (T i) (E i) (a i) (G i) (c i) (L i) (cap i) := by
  unfold primePowerLatticeRoundingAlg
  exact (Feas.sample (cs := cs) (primePowerLatticeRoundingQuery_poly hn hr hD hp hT hE ha hG hc)).bind
    (Feas.step [] (primePowerLatticeRoundingOutput_poly hn.weaken hr.weaken hD.weaken hk.weaken
      hT.weaken hE.weaken hL.weaken hcap.weaken hc.weaken Poly.var))

variable {p a t : ℕ} [hp : Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p^(a+1)} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    [IsTotallyReal F]

section
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]

theorem primePowerRoundingWidth_valid (ht : 0 < t) {S : NLat F ι} {a : MForm F ι}
    (ha : S.IsMajorized a) :
    let W := (latticeRoundingWidth (t*p) (finrank ℚ F) : F) • a.G
    TotPos W ∧ ∑ v : Place F, ((W.map v)⁻¹ * a.φ.map v).trace ≤ 1/(2^6*((t*p^2 : ℕ) : ℝ)) := by
  let N := finrank ℚ F
  let C := 64 * (t*p)^2
  have ppos : 0 < t*p := Nat.mul_pos ht hp.out.pos
  have cpos : 0 < C := by dsimp [C]; positivity
  have Npos : 0 < N := finrank_pos
  constructor
  · intro v
    rw [Matrix.map_smul_ringHom, map_natCast]
    exact (ha.pos v).smul (by exact_mod_cast latticeRoundingWidth_pos (t*p) N ppos Npos)
  · have h := ha.toTraceCond.sum_trace_le cpos
    norm_num only [latticeRoundingWidth, C, N, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h ⊢
    refine h.trans ?_
    have tp : (0 : ℝ) < ((t*p^2 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.mul_pos ht (pow_pos hp.out.pos _))
    have one : (1 : ℝ) ≤ t := by exact_mod_cast ht
    apply div_le_div_of_nonneg_left (by norm_num)
      (mul_pos (by norm_num) (by simpa only [Nat.cast_mul, Nat.cast_pow] using tp))
    calc
      _ = (64 : ℝ) * (t : ℝ) * (p : ℝ)^2 := by norm_num [mul_assoc]
      _ ≤ 64 * ((t : ℝ)*(p : ℝ))^2 := by
        have tn : 0 ≤ (t : ℝ)*((t : ℝ)-1) := mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.2 one)
        nlinarith only [mul_nonneg (sq_nonneg (p : ℝ)) tn]

set_option maxHeartbeats 600000 in
/-- One oracle draw passes the norm test with probability at least 3/4
under the conductor-scaled tolerance. The center can be arbitrary. -/
theorem primePowerLatticeRounding_reject (hz : IsPrimitiveRoot ζ (p^(a+1))) (odd : p ≠ 2)
    (ht : 0 < t) (clears : ∀ u : 𝓞 F, IsIntegral ℤ ((t : ℚ)*tr (u : F)))
    {D : ℕ} {S : NLat F ι} [S.toHermitianLattice.Full] {a : MForm F ι}
    (ha : S.IsMajorized a) {e : Fin D → ι → F}
    (he : IsZBasis (sharpMod S.carrierModule) e) {lift : (ι → F) →ₗ[F] Matrix κ κ F}
    {A : Matrix κ κ F} {ε m : ℝ} (hd : S.RoundingData lift A ε m)
    {ρ : ℚ} (hρ : latticeRoundingTheta (t*p) (finrank ℚ F) m * Real.sqrt a.s * ε ≤ ρ)
    (c : ι → F) :
    let W := (latticeRoundingWidth (t*p) (finrank ℚ F) : F) • a.G
    (primePowerInstOn (t*p^2) e a.φ W c false).law.prob {y |
      ¬ AbsLe (lift (ofCoordsOn e y - c)) ((ρ : F) • A)} ≤ 1/4 := by
  classical
  let N := finrank ℚ F
  let W := (latticeRoundingWidth (t*p) N : F) • a.G
  let J := primePowerInstOn (t*p^2) e a.φ W c false
  let x := Real.log (20 * N * m)
  let b := latticeRoundingTheta (t*p) N m * Real.sqrt a.s
  have Npos : 0 < N := finrank_pos
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast Npos
  have hm : 1 ≤ m := hd.one_le
  have hx : 1 ≤ x := by
    dsimp only [x]
    have bound : (20 : ℝ) ≤ 20 * N * m := by nlinarith [mul_nonneg (sub_nonneg.2 hN) (sub_nonneg.2 hm)]
    have hlog : (1 : ℝ) ≤ Real.log 20 := by interval
    exact hlog.trans (Real.log_le_log (by norm_num) bound)
  have hb : 0 ≤ b := by dsimp [b, latticeRoundingTheta]; positivity
  have hbd : b * ε ≤ (ρ : ℝ) := hρ
  obtain ⟨Z,hZ,hpass⟩ := hd.exists_points
  obtain ⟨hW,htrace⟩ := primePowerRoundingWidth_valid (p := p) ht ha
  have card : (Fintype.card ((v : Place F) × Z v) : ℝ) ≤ (N : ℝ) * m := by
    simp only [Fintype.card_sigma, Fintype.card_coe, Nat.cast_sum]
    refine (Finset.sum_le_sum fun v _ => (hZ v).2).trans_eq ?_
    simp [card_place, N]
  have tail (q : (v : Place F) × Z v) :=
    primePowerInstOn_tail hz odd ht clears ha.integral.val ha.integral.totPos hW htrace he c false q.1 q.2.1 hx
  have pointwise (y : Fin D → ℤ) (v : Place F) (z : ι → ℂ) (hz' : z ∈ Z v)
      (hy : ‖complexValue (atPlace v (ofCoordsOn e y - c)) z‖ ^ 2 ≤
        x * N * hermitianProduct (W.map v) z) :
      ‖complexValue (atPlace v (ofCoordsOn e y - c)) z‖ ≤ b := by
    apply le_of_sq_le_sq _ hb
    have hg := ha.herm_le ((hZ v).1 hz')
    have hs : (0 : ℝ) < a.s := by exact_mod_cast ha.s_pos
    have hwidth : hermitianProduct (W.map v) z =
        (64 * ((t*p : ℕ) : ℝ)^2 * N) * hermitianProduct (a.G.map v) z := by
      rw [Matrix.map_smul_ringHom, hermitianProduct_smul, map_natCast]
      simp only [latticeRoundingWidth, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [hwidth] at hy
    calc _ ≤ x * N * ((64 * ((t*p : ℕ) : ℝ)^2 * N) * a.s) :=
          hy.trans (by gcongr)
      _ = b^2 := by
          dsimp only [b, latticeRoundingTheta]
          rw [mul_pow, mul_pow, Real.sq_sqrt hs.le, Real.sq_sqrt (zero_le_one.trans hx)]
          push_cast
          ring
  change J.law.prob _ ≤ _
  refine (PMF.pr_le_sum_of_subset (E := fun q : (v : Place F) × Z v => {y |
    ¬ ‖complexValue (atPlace q.1 (ofCoordsOn e y - c)) q.2.1‖ ^ 2 ≤
      x * N * hermitianProduct (W.map q.1) q.2.1}) _ ?_).trans
    ((Finset.sum_le_sum fun q _ => tail q).trans ?_)
  · intro y hy
    by_contra! good
    exact hy (hpass b ρ _ hb hbd fun v z hz' => pointwise y v z hz' (le_of_not_gt (good ⟨v,z,hz'⟩)))
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    calc _ ≤ (N : ℝ) * m * (5 * Real.exp (-x)) := by gcongr
      _ = 1/4 := by
        rw [show x = Real.log (20 * N * m) from rfl, Real.exp_neg, Real.exp_log (by positivity)]
        field_simp; norm_num

end

variable {n r D k : ℕ} {θ : Basis (Fin n) ℚ F} {T : Fin n → Fin n → Fin n → ℚ}

set_option maxHeartbeats 900000 in
/-- One written oracle attempt uses a valid query. Every nonfailure
answer is an intrinsic rounding certificate, and every permitted Gaussian
oracle rejects with probability at most one half. -/
theorem primePowerLatticeRoundingAlg_spec (hz : IsPrimitiveRoot ζ (p^(a+1))) (odd : p ≠ 2)
    (hT : IsMultiplicationTable θ T) (traceData : PrimePowerRealTraceData p a θ)
    (B₀ : Basis (Fin n) ℤ (𝓞 F)) (hB₀ : ∀ i, (B₀ i : F) = θ i)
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
    (hρ : latticeRoundingTheta (primePowerWrittenTraceDenominator T*p) (finrank ℚ F) m * Real.sqrt a.s * ε ≤ ρ)
    (answers : AllowedAnswers SamplingAndCoins) :
    let trial := primePowerLatticeRoundingAlg p T E a₀ G c L cap
    trial.Asks answers (OnInstance D) ∧ trial.prob gauss (· = none) ≤ 1/2 ∧
      trial.Sure answers (fun opt => ∀ x, opt = some x →
        S.Rounded lift B ρ (fun j => θ.equivFun.symm (c j)) (fun j => θ.equivFun.symm (x j))) := by
  let t := primePowerWrittenTraceDenominator T
  have clear := primePowerTraceDenominator_spec traceData B₀ hB₀
  rw [← primePowerWrittenTraceDenominator_eq hT traceData] at clear
  have hOne := primePowerUnitRow_eq hT traceData
  let J := primePowerLatticeRoundingQuery p T E a₀ G c
  let e (j : Fin D) (u : Fin r) := θ.equivFun.symm (E j u)
  let c' (j : Fin r) := θ.equivFun.symm (c j)
  let W := (latticeRoundingWidth (t*p) (finrank ℚ F) : F) • a.G
  let O (y : Fin D → ℤ) := primePowerLatticeRoundingOutput T E L cap c y
  let failure : Set (Fin D → ℤ) := {y | O y = none}
  have hN : finrank ℚ F = n := by simpa using Module.finrank_eq_card_basis θ
  have width : (((latticeRoundingWidth (t*p) n : ℚ) • G).map θ.equivFun.symm) = W := by
    apply Matrix.ext
    intro i j
    change θ.equivFun.symm ((latticeRoundingWidth (t*p) n : ℚ) • G i j) =
      (latticeRoundingWidth (t*p) (finrank ℚ F) : F) * a.G i j
    rw [hN, map_smul, Rat.smul_def, Rat.cast_natCast, ← hG]
    rfl
  have query : J = primePowerInstOn (t*p^2) e a.φ W c' false := by
    unfold J primePowerLatticeRoundingQuery
    rw [primePowerLatticeSampler_eq hT (t*p^2) E a₀ _ c false, ha₀, width]
  obtain ⟨positive,tr⟩ := primePowerRoundingWidth_valid (p := p) clear.1 ha
  have valid : J.Valid := query ▸ (valid_primePowerInstOn odd hz clear.1 clear.2.2 ha.integral.val ha.integral.totPos
    positive tr he c' false).1
  have lawEq : J.law = (primePowerInstOn (t*p^2) e a.φ W c' false).law := by
    let fixedLaw (Q : SamplingInstance) (d : Q.D = D) : PMF (Fin D → ℤ) :=
      cast (congrArg (fun m => PMF (Fin m → ℤ)) d) Q.law
    have eq {Q R : SamplingInstance} (dQ : Q.D = D) (dR : R.D = D) (h : Q = R) :
        fixedLaw Q dQ = fixedLaw R dR := by subst R; rfl
    exact eq rfl rfl query
  have accept (y : Fin D → ℤ) :
      periodRoundingAccept T L cap c (primePowerLatticeAnswer T E y) ↔
        AbsLe (lift (ofCoordsOn e y - c')) ((ρ : F) • B) := by
    have test := primePowerRoundingAccept_iff hT L cap c
      (primePowerLatticeAnswer T E y) lift formula
    rw [hcap] at test
    change periodRoundingAccept T L cap c _ ↔
      AbsLe (lift ((fun j => θ.equivFun.symm (primePowerLatticeAnswer T E y j)) - c')) _ at test
    rw [primePowerLatticeAnswer_eq hT hOne E y] at test
    exact test
  have failureBound : J.law.prob failure ≤ 1/4 := by
    rw [lawEq]
    refine (PMF.pr_mono _ ?_).trans (primePowerLatticeRounding_reject hz odd clear.1 clear.2.2 ha he hd hρ c')
    intro y hy
    change primePowerLatticeRoundingOutput T E L cap c y = none at hy
    dsimp only [primePowerLatticeRoundingOutput] at hy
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
    change primePowerLatticeRoundingOutput T E L cap c y = some x at success
    dsimp only [primePowerLatticeRoundingOutput] at success
    split at success
    · rename_i pass
      have eq := Option.some.inj success
      subst x
      have decoded := primePowerLatticeAnswer_eq hT hOne E y
      rw [decoded]
      exact ⟨he.ofCoordsOn_mem y, (accept y).1 pass⟩
    · contradiction

end PrimeFiltration
