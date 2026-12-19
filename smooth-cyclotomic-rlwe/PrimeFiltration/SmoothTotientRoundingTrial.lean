import PrimeFiltration.SmoothTotientRoundingLaw
import PrimeFiltration.SmoothTotientSampler
import PrimeFiltration.TableLatticeAnswer

namespace PrimeFiltration

open QL Matrix NumberField Module OneField
open scoped ENNReal MatrixOrder

/-- The query for one rounding attempt on a written majorant. -/
def smoothLatticeRoundingQuery {n r D : ℕ} (p : ℕ) (T : Fin n → Fin n → Fin n → ℚ)
    (E : Fin D → Fin r → Fin n → ℚ) (a G : Matrix (Fin r) (Fin r) (Fin n → ℚ))
    (c : Fin r → Fin n → ℚ) : SamplingInstance :=
  primePowerLatticeSampler (n*p^2) T E a ((latticeRoundingWidth (n*p) n : ℚ) • G) c false

/-- Decode the sample and apply the exact written acceptance test. -/
noncomputable def smoothLatticeRoundingOutput {n r D k : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (E : Fin D → Fin r → Fin n → ℚ) (L : Fin k → Fin k → Fin r → ℚ)
    (cap : Matrix (Fin k) (Fin k) (Fin n → ℚ)) (c : Fin r → Fin n → ℚ) (y : Fin D → ℤ) :
    Option (Fin r → Fin n → ℚ) := by
  classical
  exact let x := tableLatticeAnswer T E y
    if periodRoundingAccept T L cap c x then some x else none

/-- A bounded attempt using one Gaussian-oracle call. -/
noncomputable def smoothLatticeRoundingAlg {n r D k : ℕ} (p : ℕ)
    (T : Fin n → Fin n → Fin n → ℚ) (E : Fin D → Fin r → Fin n → ℚ)
    (a G : Matrix (Fin r) (Fin r) (Fin n → ℚ)) (c : Fin r → Fin n → ℚ)
    (L : Fin k → Fin k → Fin r → ℚ) (cap : Matrix (Fin k) (Fin k) (Fin n → ℚ)) :
    Alg SamplingAndCoins (Option (Fin r → Fin n → ℚ)) :=
  (sample (smoothLatticeRoundingQuery p T E a G c)).bind fun y =>
    Alg.step [] (smoothLatticeRoundingOutput T E L cap c y)

theorem smoothLatticeRoundingQuery_poly {Γ : Ctx} {n r D p : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {E : ∀ i, Fin (D i) → Fin (r i) → Fin (n i) → ℚ}
    {a G : ∀ i, Matrix (Fin (r i)) (Fin (r i)) (Fin (n i) → ℚ)}
    {c : ∀ i, Fin (r i) → Fin (n i) → ℚ}
    (hn : PolyU Γ n) (hr : PolyU Γ r) (hD : PolyU Γ D) (hp : Poly Γ p) (hT : Poly Γ T)
    (hE : Poly Γ E) (ha : Poly Γ a) (hG : Poly Γ G) (hc : Poly Γ c) :
    Poly Γ fun i => smoothLatticeRoundingQuery (p i) (T i) (E i) (a i) (G i) (c i) := by
  have t := hn.toPoly
  have wide := t.nat_mul hp
  have coeff : Poly Γ fun i => (latticeRoundingWidth (n i*p i) (n i) : ℚ) := by
    unfold latticeRoundingWidth
    exact (((Poly.const 64).nat_mul (wide.nat_pow (Poly.un_const 2))).nat_mul hn.toPoly).rat_natCast
  have width : Poly Γ fun i => (latticeRoundingWidth (n i*p i) (n i) : ℚ) • G i := by
    apply Poly.lam (PolyEnum.fin hr)
    apply Poly.lam (PolyEnum.fin hr).weaken
    apply Poly.lam (PolyEnum.fin hn).weaken.weaken
    simp only [Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
    exact coeff.weaken.weaken.weaken.rat_mul
      (((hG.weaken.weaken.weaken.app Poly.var.weaken.weaken).app Poly.var.weaken).app Poly.var)
  exact primePowerLatticeSampler_poly hn hr hD (t.nat_mul (hp.nat_pow (Poly.un_const 2))) hT hE ha width hc (Poly.const false)

theorem smoothLatticeRoundingOutput_poly {Γ : Ctx} {n r D k : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {E : ∀ i, Fin (D i) → Fin (r i) → Fin (n i) → ℚ}
    {L : ∀ i, Fin (k i) → Fin (k i) → Fin (r i) → ℚ}
    {cap : ∀ i, Matrix (Fin (k i)) (Fin (k i)) (Fin (n i) → ℚ)}
    {c : ∀ i, Fin (r i) → Fin (n i) → ℚ} {y : ∀ i, Fin (D i) → ℤ}
    (hn : PolyU Γ n) (hr : PolyU Γ r) (hD : PolyU Γ D) (hk : PolyU Γ k) (hT : Poly Γ T)
    (hE : Poly Γ E) (hL : Poly Γ L) (hcap : Poly Γ cap) (hc : Poly Γ c) (hy : Poly Γ y) :
    Poly Γ fun i => smoothLatticeRoundingOutput (T i) (E i) (L i) (cap i) (c i) (y i) := by
  classical
  have answer := tableLatticeAnswer_poly hn hr hD hT hE hy
  exact Poly.ite' (periodRoundingAccept_poly hn hr hk hT hL hcap hc answer) answer.some Poly.none

theorem smoothLatticeRoundingAlg_feas {Γ : Ctx} {n r D k p : Γ.ι → ℕ} (cs : ℕ)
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
      smoothLatticeRoundingAlg (p i) (T i) (E i) (a i) (G i) (c i) (L i) (cap i) := by
  unfold smoothLatticeRoundingAlg
  exact (Feas.sample (cs := cs) (smoothLatticeRoundingQuery_poly hn hr hD hp hT hE ha hG hc)).bind
    (Feas.step [] (smoothLatticeRoundingOutput_poly hn.weaken hr.weaken hD.weaken hk.weaken
      hT.weaken hE.weaken hL.weaken hcap.weaken hc.weaken Poly.var))

variable {p : ℕ} [NeZero p] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K} [IsTotallyReal F]

variable {n r D k : ℕ} {θ : Basis (Fin n) ℚ F} {T : Fin n → Fin n → Fin n → ℚ}

set_option maxHeartbeats 900000 in
/-- One written oracle attempt uses a valid query. Every nonfailure
answer is an intrinsic rounding certificate, and every permitted Gaussian
oracle rejects with probability at most one half. -/
theorem smoothLatticeRoundingAlg_spec (root : IsPrimitiveRoot ζ p) (hT : IsMultiplicationTable θ T)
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
    (hρ : latticeRoundingTheta (finrank ℚ F*p) (finrank ℚ F) m * Real.sqrt a.s * ε ≤ ρ)
    (answers : AllowedAnswers SamplingAndCoins) :
    let trial := smoothLatticeRoundingAlg p T E a₀ G c L cap
    trial.Asks answers (OnInstance D) ∧ trial.prob gauss (· = none) ≤ 1/2 ∧
      trial.Sure answers (fun opt => ∀ x, opt = some x →
        S.Rounded lift B ρ (fun j => θ.equivFun.symm (c j)) (fun j => θ.equivFun.symm (x j))) := by
  let t := finrank ℚ F
  have ht : 0 < t := finrank_pos
  let J := smoothLatticeRoundingQuery p T E a₀ G c
  let e (j : Fin D) (u : Fin r) := θ.equivFun.symm (E j u)
  let c' (j : Fin r) := θ.equivFun.symm (c j)
  let W := (latticeRoundingWidth (t*p) (finrank ℚ F) : F) • a.G
  let O (y : Fin D → ℤ) := smoothLatticeRoundingOutput T E L cap c y
  let failure : Set (Fin D → ℤ) := {y | O y = none}
  have hN : finrank ℚ F = n := by simpa using Module.finrank_eq_card_basis θ
  have width : (((latticeRoundingWidth (n*p) n : ℚ) • G).map θ.equivFun.symm) = W := by
    apply Matrix.ext
    intro i j
    change θ.equivFun.symm ((latticeRoundingWidth (n*p) n : ℚ) • G i j) =
      (latticeRoundingWidth (t*p) (finrank ℚ F) : F) * a.G i j
    rw [hN, show t*p = n*p from congrArg (· * p) hN, map_smul, Rat.smul_def, Rat.cast_natCast, ← hG]
    rfl
  have query : J = primePowerInstOn (t*p^2) e a.φ W c' false := by
    unfold J smoothLatticeRoundingQuery
    have scale : n*p^2 = t*p^2 := congrArg (· * p^2) hN.symm
    rw [scale, primePowerLatticeSampler_eq hT (t*p^2) E a₀ _ c false, ha₀, width]
  obtain ⟨positive,tr⟩ := smoothRoundingWidth_valid (m := p) ha
  have valid : J.Valid := query ▸ (valid_tableInstOn (NeZero.pos p) (fun _ hx => cyclotomic_smul_mem_of_mem_sharpMod root F hx) ht
    (degree_mul_normalizedTrace_integral F) ha.integral.val ha.integral.totPos
    positive tr he c' false).1
  have lawEq : J.law = (primePowerInstOn (t*p^2) e a.φ W c' false).law := by
    let fixedLaw (Q : SamplingInstance) (d : Q.D = D) : PMF (Fin D → ℤ) :=
      cast (congrArg (fun m => PMF (Fin m → ℤ)) d) Q.law
    have eq {Q R : SamplingInstance} (dQ : Q.D = D) (dR : R.D = D) (h : Q = R) :
        fixedLaw Q dQ = fixedLaw R dR := by subst R; rfl
    exact eq rfl rfl query
  have accept (y : Fin D → ℤ) :
      periodRoundingAccept T L cap c (tableLatticeAnswer T E y) ↔
        AbsLe (lift (ofCoordsOn e y - c')) ((ρ : F) • B) := by
    have test := primePowerRoundingAccept_iff hT L cap c
      (tableLatticeAnswer T E y) lift formula
    rw [hcap] at test
    change periodRoundingAccept T L cap c _ ↔
      AbsLe (lift ((fun j => θ.equivFun.symm (tableLatticeAnswer T E y j)) - c')) _ at test
    rw [tableLatticeAnswer_eq hT E y] at test
    exact test
  have failureBound : J.law.prob failure ≤ 1/4 := by
    rw [lawEq]
    refine (PMF.pr_mono _ ?_).trans (smoothLatticeRounding_reject root ha he hd hρ c')
    intro y hy
    change smoothLatticeRoundingOutput T E L cap c y = none at hy
    dsimp only [smoothLatticeRoundingOutput] at hy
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
    change smoothLatticeRoundingOutput T E L cap c y = some x at success
    dsimp only [smoothLatticeRoundingOutput] at success
    split at success
    · rename_i pass
      have eq := Option.some.inj success
      subst x
      have decoded := tableLatticeAnswer_eq hT E y
      rw [decoded]
      exact ⟨he.ofCoordsOn_mem y, (accept y).1 pass⟩
    · contradiction

end PrimeFiltration
