import PrimeFiltration.PeriodTableauLoop
import PrimeFiltration.SmoothTotientTableauCoins

namespace PrimeFiltration
open QL QL.P01 QL.Shape QL.Square QL.Descent Matrix Module NumberField OneField
open scoped MatrixOrder ENNReal

/-- Update a written covariance history from the first accepted batch in a
bounded series of fresh trials. Once failed, the loop preserves failure. -/
noncomputable def smoothTableauHistoryRound {n δ g j r u N : ℕ} (m : ℕ) [NeZero m] (b : ℚ)
    (D : Matrix (Fin N) (Fin n) ℚ) (T : Fin n → Fin n → Fin n → ℚ) (one : Fin n → ℚ) (x : WrittenLattice n δ) (hg : g ∈ Set.Ioo 0 δ)
    (e : Fin r ≃ SST ((2*j) • ω δ g)) (f : Fin u ≃ SST (j • ω δ g))
    (K₁ : WrittenCovariance (n := n) (r := r)) (retries : ℕ) :
    Option (WrittenCovarianceHistory n r) → Alg SamplingAndCoins (Option (WrittenCovarianceHistory n r))
  | none => pure none
  | some history =>
    let B := nextTableauCovariance (rationalTableauProject hg e) K₁ history
    (Alg.tries retries (smoothTableauCoinTrial (m := m) b D T one x hg e f B)).bind fun ret =>
      Alg.step [] (ret.map fun D => history ++ [D])

/-- Run the bounded low-rank covariance iteration with exact acceptance at
each round. The returned history is sufficient to reconstruct both forms. -/
noncomputable def smoothTableauHistoryLoop {n δ g j r u N : ℕ} (m : ℕ) [NeZero m] (b : ℚ)
    (D : Matrix (Fin N) (Fin n) ℚ) (T : Fin n → Fin n → Fin n → ℚ) (one : Fin n → ℚ) (x : WrittenLattice n δ) (hg : g ∈ Set.Ioo 0 δ)
    (e : Fin r ≃ SST ((2*j) • ω δ g)) (f : Fin u ≃ SST (j • ω δ g))
    (K₁ : WrittenCovariance (n := n) (r := r)) (rounds : ℕ) :
    Alg SamplingAndCoins (Option (WrittenCovarianceHistory n r)) :=
  Alg.forEach (List.range rounds) (some []) fun _ =>
    smoothTableauHistoryRound m b D T one x hg e f K₁ (rounds+1)

private theorem tableauLoop_budget (R : ℕ) : (R : ℝ≥0∞) * (1/2)^(R+1) ≤ 1/2 := by
  have h : (R : ℝ≥0∞) ≤ (2 : ℝ≥0∞)^R := by
    exact_mod_cast (Nat.lt_two_pow_self (n := R)).le
  calc
    _ ≤ (2 : ℝ≥0∞)^R * (1/2)^(R+1) := mul_le_mul_left h _
    _ = _ := by
      rw [pow_succ (1/2 : ℝ≥0∞), ← mul_assoc, one_div, ← ENNReal.inv_pow, ENNReal.mul_inv_cancel]
      · simp
      · positivity
      · exact ENNReal.pow_ne_top (by simp)

variable {p n δ g j r u : ℕ} [NeZero p] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ F}
    {T : Fin n → Fin n → Fin n → ℚ}
    [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound] [IsTotallyReal F]

set_option maxHeartbeats 1900000 in
/-- The bounded fair-coin loop returns a full history satisfying the
intrinsic low-rank covariance invariants, or rejects with probability
at most one half over all rounds. -/
theorem smoothTableauHistoryLoop_spec
    (hz : IsPrimitiveRoot ζ p) (B₀ : Basis (Fin n) ℤ (𝓞 F)) (hB₀ : ∀ i, (B₀ i : F) = θ i)
    (D : Matrix (Fin (hz.powerBasis ℚ).dim) (Fin n) ℚ)
    (cols : ∀ i, D.col i = (hz.powerBasis ℚ).basis.equivFun ((B₀ i : F) : K))
    (short : ∀ (v : Place F) j, |v (B₀ j : F)| ≤ p)
    (hT : IsMultiplicationTable θ T) (one : Fin n → ℚ) (hOne : θ.equivFun.symm one = 1)
    (x : WrittenLattice n δ) (U : LatData F (Fin δ)) (hx : IsEncodingOf θ x U.lat)
    (v₀ : Place F) (hg : g ∈ Set.Ioo 0 δ) (hj : 2 ≤ j)
    (e : Fin r ≃ SST ((2*j) • ω δ g)) (f : Fin u ≃ SST (j • ω δ g))
    (b : ℚ) (hb : 0 < b) (K₁ : WrittenCovariance (n := n) (r := r))
    (lo : ∀ v : Place F, ((b : ℝ)/12) • (calculus U hg j).L.T.map v ≤
      (decodeTableauForm θ e K₁).map v)
    (hi : ∀ v : Place F, (decodeTableauForm θ e K₁).map v ≤
      (2*(b : ℝ)/3) • (calculus U hg j).L.T.map v)
    (R : ℕ) (answers : AllowedAnswers SamplingAndCoins) :
    let s := sketchBatchSize n (3*nZ δ (2*j)) (tg δ g) (cLow δ)
    let alg := smoothTableauHistoryLoop p b D T one x hg e f K₁ R
    alg.Abides answers (OnInstance n) (fun opt => ∀ hist ∈ opt, hist.length = R ∧
      TableauSumInv (calculus U hg j) s b (decodeTableauForm θ e K₁)
        (fun l => decodeTableauForm θ e (hist.getD l 0)) R) ∧
    alg.prob gauss (· = none) ≤ 1/2 := by
  classical
  let C := calculus U hg j
  let valid := valid_calculus U hg j hj
  let s := sketchBatchSize n (3*nZ δ (2*j)) (tg δ g) (cLow δ)
  let K₀ := decodeTableauForm θ e K₁
  let P := rationalTableauProject hg e
  have project : C.projMat.submatrix (Prod.map e e) (Prod.map e e) = (P.map (Rat.cast : ℚ → F))ᵀ := rfl
  let decode (hist : WrittenCovarianceHistory n r) l := decodeTableauForm θ e (hist.getD l 0)
  let Inv (hist : WrittenCovarianceHistory n r) := TableauSumInv C s b K₀ (decode hist) hist.length
  let step := smoothTableauHistoryRound p b D T one x hg e f K₁ (R+1)
  let alg := smoothTableauHistoryLoop p b D T one x hg e f K₁ R
  have init : Inv [] := tableauSum_zero C K₀ _ s hb.le
  have localStep (hist : WrittenCovarianceHistory n r) (inv : Inv hist)
      (ans : AllowedAnswers SamplingAndCoins) :
      (step (some hist)).Abides ans (OnInstance n) (fun o => ∀ next ∈ o,
        next.length = hist.length+1 ∧ Inv next) ∧
      (step (some hist)).prob gauss (· = none) ≤ (1/2)^(R+1) := by
    let B := nextTableauCovariance P K₁ hist
    let X := tableauToSketch C K₀ (decode hist) hist.length
    let t := smoothTableauCoinTrial (m := p) b D T one x hg e f B
    have matrix : B.map θ.equivFun.symm = X.submatrix e e :=
      nextTableauCovariance_eq C θ e valid P project K₁ hist
    have bounds v := inv.toSketch_between C hb.le lo hi v
    have symmetric : X.IsSymm := by
      apply Matrix.ext
      intro a c
      apply v₀.injective
      exact (bounds v₀).1.isHermitian.apply a c
    have basis : B₀.localizationLocalization ℚ (nonZeroDivisors ℤ) F = θ := by
      apply DFunLike.ext
      intro j
      exact (Basis.localizationLocalization_apply ..).trans (hB₀ j)
    have prob := smoothTableauCoinTrial_reject_half hz B₀ D cols short
      (basis.symm ▸ hT) one (basis.symm ▸ hOne) x U (basis.symm ▸ hx) v₀ hg hj e f b hb
      B X (basis.symm ▸ matrix) symmetric (fun v => (bounds v).1) (fun v => (bounds v).2)
    have sure := smoothTableauCoinTrial_sure (m := p) hT one hOne D x U hx v₀ hg hj e f b hb B X matrix ans
    have asks : t.Asks ans (OnInstance n) :=
      smoothSketchCoinTrial_asks p _ _ _ b D T _ _ B _ _ ans
    let g (ret : Option (WrittenCovariance (n := n) (r := r))) :=
      ret.map fun D => hist ++ [D]
    change ((Alg.tries (R+1) t).bind fun ret => Alg.step [] (g ret)).Abides ans (OnInstance n) _ ∧ _
    refine ⟨⟨?_, asks.tries.bind fun _ _ => Alg.Asks.step⟩, ?_⟩
    · intro out results next accepted
      obtain ⟨ret, retOut, outEq⟩ := Alg.out_bind.mp results
      have h : g ret = some next := (Alg.out_step.mp outEq).symm.trans accepted
      cases ret with
      | none => contradiction
      | some D =>
        have eq : hist ++ [D] = next := Option.some.inj h
        subst next
        obtain ⟨z, cov, passed⟩ := sure _ (Alg.out_tries retOut) D rfl
        exact ⟨List.length_append .., tableauHistory_append C θ e valid hb.le K₀ hist D inv cov passed⟩
    · change ((Alg.tries (R+1) t).bind fun ret => Alg.step [] (g ret)).prob gauss (· = none) ≤ _
      rw [Alg.prob_bind_step]
      have evt (o : Option (WrittenCovariance (n := n) (r := r))) : (g o = none) = (o = none) := by
        cases o <;> simp [g]
      simp only [evt]
      exact Alg.prob_tries prob
  let safe (pre : List ℕ) (o : Option (WrittenCovarianceHistory n r)) :=
    ∀ hist ∈ o, hist.length = pre.length ∧ Inv hist
  have safe₀ : safe [] (some []) := by
    intro hist h
    exact Option.some.inj h ▸ ⟨rfl,init⟩
  have maintained : alg.Abides answers (OnInstance n) (safe (List.range R)) := by
    apply Alg.Abides.forEach safe safe₀
    intro pre _ _ o _ h
    cases o with
    | none =>
      change (pure none : Alg SamplingAndCoins (Option (WrittenCovarianceHistory n r))).Abides _ _ _
      exact ⟨by intro o out; simp [Alg.out_pure.mp out, safe], Alg.Asks.pure⟩
    | some a =>
      obtain ⟨len, inv⟩ := h a rfl
      simpa only [safe, List.length_append, List.length_singleton, len] using (localStep a inv answers).1
  let success (pre : List ℕ) (o : Option (WrittenCovarianceHistory n r)) :=
    ∃ hist, o = some hist ∧ hist.length = pre.length ∧ Inv hist
  have failure : Alg.pr (gauss.fn 0) alg (fun o => ¬success (List.range R) o) ≤
      ((List.range R).map (fun _ => (1/2 : ℝ≥0∞)^(R+1))).sum := by
    apply Alg.prob_forEach_le success (fun _ => (1/2 : ℝ≥0∞)^(R+1))
      (show success [] (some []) from ⟨[],rfl,rfl,init⟩)
    intro u _ _ o _ before
    obtain ⟨a,rfl,len,inv⟩ := before
    obtain ⟨safeStep,fail⟩ := localStep a inv gauss.ans
    refine (Alg.prob_mono ?_).trans fail
    rintro (_ | next) out bad
    · rfl
    · obtain ⟨len', inv'⟩ := safeStep.sure _ out next rfl
      exact (bad ⟨next,rfl,by simpa only [List.length_append, List.length_singleton, len] using len',inv'⟩).elim
  dsimp only
  refine ⟨⟨?_,maintained.asks⟩, (Alg.prob_mono (fun opt _ hn => ?_)).trans (failure.trans ?_)⟩
  · intro opt out hist accepted
    have final := maintained.sure opt out hist accepted
    obtain ⟨len, inv⟩ := final
    simp only [List.length_range] at len
    exact ⟨len,len ▸ inv⟩
  · rintro ⟨a,eq,_⟩
    rw [hn] at eq
    contradiction
  · simpa only [List.map_const', List.sum_replicate, List.length_range, nsmul_eq_mul] using tableauLoop_budget R

end PrimeFiltration
