import PrimeFiltration.SmoothTotientRoundingTrial
import PrimeFiltration.PrimePowerWeylSharpBasis
import PrimeFiltration.TableWrittenWeyl
import PrimeFiltration.PeriodSquareSpec

namespace PrimeFiltration

open QL QL.P01 QL.Shape QL.Square QL.Maps Matrix Module NumberField OneField
open scoped ENNReal

variable {n δ r : ℕ} {ν : Shape δ} {s : Path ν ν → ℕ}

/-- One period-coordinate instance of rounding on a square-root path. -/
noncomputable def smoothSquareTrial (p : ℕ) (T : Fin n → Fin n → Fin n → ℚ) (one : Fin n → ℚ)
    (x : WrittenLattice n δ) (e : Fin r ≃ SST ν)
    (f : (a : Path ν ν) → Fin (s a) ≃ SST a.shape)
    (X : WrittenCovariance (n := n) (r := r)) (G : WrittenSquareMajorants n s) (ρ : Path ν ν → ℚ)
    (a : Path ν ν) (χ : WrittenSquareFunctionals n s) :
    Alg SamplingAndCoins (Option (Fin (s a) → Fin n → ℚ)) :=
  let D := primePowerSharpRows T
  let E := writtenSharpLatticeBasis
    (writtenSharpLatticeRows T D (tableWrittenWeylLattice T one x a.shape (f a)))
  let H := tableWrittenWeylMetric T one x.2 ν e
  let L := rationalSquareRoundingLift a e (f a)
  let c := writtenFilteredCenter Finset.univ X (fun b => rationalSquareRoundingTheta b e (f b))
    (fun b => rationalSquareRoundingComp b e (f b)) χ a
  smoothLatticeRoundingAlg p T E (G a).1 (G a).2 c L (writtenRoundingCap (ρ a) H)

/-- The actual bounded square-root step over the written period field. -/
noncomputable def smoothSquare [Part3.Apps] [Pow2Rule] (p : ℕ) (T : Fin n → Fin n → Fin n → ℚ) (one : Fin n → ℚ)
    (x : WrittenLattice n δ) (e : Fin r ≃ SST ν) (f : (a : Path ν ν) → Fin (s a) ≃ SST a.shape)
    (G : WrittenSquareMajorants n s) (scale : Path ν ν → ℚ) :
    Alg SamplingAndCoins (Option (WrittenCovariance (n := n) (r := r) ×
      WrittenCovariance (n := n) (r := r) × ℚ)) :=
  let H := tableWrittenWeylMetric T one x.2 ν e
  let ρ := writtenSquareTolerances (n*p) n ν scale
  let X := nearX (∑ a, ρ a)
  let run := filteredRoundingLoop (smoothSquareTrial p T one x e f ((X/2 : ℚ) • H) G ρ)
    (Finset.univ : Finset (Path ν ν)).sort (fun _ _ _ => 0)
  run.andThen fun χ =>
    let B := writtenSquareRounded e f χ
    let b := 5/4 * X * (r : ℚ)
    Alg.step [] (some (B + Bᵀ, b • H, b))


variable {p D : ℕ} [NeZero p] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ F}
    {T : Fin n → Fin n → Fin n → ℚ} [IsTotallyReal F]
set_option maxHeartbeats 1250000 in
theorem smoothSquareTrial_spec (hz : IsPrimitiveRoot ζ p)
    (B₀ : Basis (Fin n) ℤ (𝓞 F)) (hB₀ : ∀ i, (B₀ i : F) = θ i)
    (hT : IsMultiplicationTable θ T) (one : Fin n → ℚ) (hOne : θ.equivFun.symm one = 1)
    (x : WrittenLattice n δ) (U : LatData F (Fin δ)) (hx : IsEncodingOf θ x U.lat)
    (v₀ : Place F) (e : Fin r ≃ SST ν)
    (f : (a : Path ν ν) → Fin (s a) ≃ SST a.shape)
    (X : WrittenCovariance (n := n) (r := r)) (Y : Matrix (SST ν) (SST ν) F)
    (written : X.map θ.equivFun.symm = Y.submatrix e e)
    (G : WrittenSquareMajorants n s) (ρ : Path ν ν → ℚ) (a : Path ν ν)
    (χ : WrittenSquareFunctionals n s) (major : MForm F (SST a.shape)) (bound : s a*n ≤ D)
    (good : (U.weylN a.shape).IsMajorized major)
    (a₀ : (G a).1.map θ.equivFun.symm = major.φ.submatrix (f a) (f a))
    (aG : (G a).2.map θ.equivFun.symm = major.G.submatrix (f a) (f a))
    (hρ : latticeRoundingTheta (n*p) (finrank ℚ F) (mRoot δ ν.cols) * Real.sqrt major.s * epsRoot a ≤ ρ a)
    (answers : AllowedAnswers SamplingAndCoins) :
    let C := rootFiltered (ν := ν) U (varpi Path.R F)
    let trial := smoothSquareTrial p T one x e f X G ρ a χ
    let center := (2⁻¹ : F) • C.center Finset.univ Y (fun b i => θ.equivFun.symm (χ b ((f b).symm i))) a
    trial.Asks answers (OnInstance D) ∧
      trial.Sure answers (fun o => ∀ u ∈ o, (C.L a).Rounded (C.hatLift a)
        (fromBlocks (U.weylN ν).T 0 0 (U.weylN ν).T) (ρ a) center
        (fun i => θ.equivFun.symm (u ((f a).symm i)))) ∧
      trial.prob gauss (· = none) ≤ 1/2 := by
  let C := rootFiltered (ν := ν) U (varpi Path.R F)
  let E := writtenSharpLatticeBasis (writtenSharpLatticeRows T (primePowerSharpRows T)
    (tableWrittenWeylLattice T one x a.shape (f a)))
  let H := tableWrittenWeylMetric T one x.2 ν e
  let L := rationalSquareRoundingLift a e (f a)
  let c := writtenFilteredCenter Finset.univ X (fun b => rationalSquareRoundingTheta b e (f b))
    (fun b => rationalSquareRoundingComp b e (f b)) χ a
  let S := reindexNLat (C.L a) (f a)
  let q := roundingBlockCoordinates e
  let M := fromBlocks (U.weylN ν).T 0 0 (U.weylN ν).T
  let : S.toHermitianLattice.Full := S.full
  have he : IsZBasis (sharpMod S.carrierModule) (fun k i => θ.equivFun.symm (E k i)) :=
    primePowerWeylSharpBasis_decode hT B₀ hB₀ x U hx a.shape (f a)
  have metric : H.map θ.equivFun.symm = (U.weylN ν).T.submatrix e e := by
    have h := tableWrittenWeylMetric_eq hT one hOne x.2 ν e
    rw [primePowerLatDataMetric_eq x U hx v₀] at h
    exact h
  have hn : 0 < n := by
    rw [← Fintype.card_fin n, ← Module.finrank_eq_card_basis θ]
    exact finrank_pos
  have hs : 0 < s a := ((f a).symm (ssTop _)).pos
  have proj : IsProj U Path.R (varpi Path.R F) := isProj_varpi (decompHyp_path ν ν).hom U
  have rd := (valid_rootFiltered U proj).roundingData (U.weyl ν).over a
    (m := (mRoot δ ν.cols : ℝ)) (by exact_mod_cast one_le_mRoot δ ν.cols)
    (fun v => by exact_mod_cast card_Z_rootFiltered U proj a v)
  have data := reindexNLat_roundingData (C.L a) (C.hatLift a) M (f a) q rd
  have nf : finrank ℚ F = n := by simpa using finrank_eq_card_basis θ
  have tol : latticeRoundingTheta (finrank ℚ F*p) (finrank ℚ F)
      (mRoot δ ν.cols) * Real.sqrt major.s * epsRoot a ≤ ρ a := by
    rw [nf]
    simpa only [nf] using hρ
  have ok := smoothLatticeRoundingAlg_spec hz hT (Nat.mul_pos hs hn)
    (reindexNLat_isMajorized (C.L a) (f a) major good) E he (G a).1 (G a).2 a₀ aG
    c L (writtenRoundingCap (ρ a) H) (rationalSquareRoundingLift_eq a e (f a) U)
    data (writtenRoundingCap_eq θ e (ρ a) metric) tol answers
  have decodeCenter : (fun k => θ.equivFun.symm (c k)) ∘ (f a).symm =
      (2⁻¹ : F) • C.center Finset.univ Y (fun b i => θ.equivFun.symm (χ b ((f b).symm i))) a := by
    funext k
    have eq := writtenSquareCenter_eq U θ e f X Y written χ a ((f a).symm k)
    dsimp only at eq
    rw [(f a).apply_symm_apply] at eq
    exact eq
  dsimp only [smoothSquareTrial]
  refine ⟨ok.1.mono (OnInstance.mono bound), ?_, ok.2.1⟩
  intro o out u mem
  have pass := ok.2.2 o out u (by simpa using mem)
  have goal := reindexNLat_rounded (C.L a) (C.hatLift a) M (f a) q pass
  rw [decodeCenter] at goal
  exact goal

variable [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]

set_option maxHeartbeats 2100000 in
/-- A successful written square-root returns an integral form majorized
by a multiple of the metric, with a half-logarithmic bound and explicit loss. -/
theorem smoothSquare_spec (hz : IsPrimitiveRoot ζ p)
    (B₀ : Basis (Fin n) ℤ (𝓞 F)) (hB₀ : ∀ i, (B₀ i : F) = θ i)
    (hT : IsMultiplicationTable θ T) (one : Fin n → ℚ) (hOne : θ.equivFun.symm one = 1)
    (x : WrittenLattice n δ) (U : LatData F (Fin δ)) (hx : IsEncodingOf θ x U.lat)
    (v₀ : Place F) (hν : ν ≠ 0) (e : Fin r ≃ SST ν)
    (f : (a : Path ν ν) → Fin (s a) ≃ SST a.shape) (G : WrittenSquareMajorants n s)
    (major : (a : Path ν ν) → MForm F (SST a.shape))
    (bound : ∀ a, s a*n ≤ D) (good : ∀ a, (U.weylN a.shape).IsMajorized (major a))
    (a₀ : ∀ a, (G a).1.map θ.equivFun.symm = (major a).φ.submatrix (f a) (f a))
    (aG : ∀ a, (G a).2.map θ.equivFun.symm = (major a).G.submatrix (f a) (f a))
    (answers : AllowedAnswers SamplingAndCoins) :
    let alg := smoothSquare p T one x e f G (fun a => (major a).s)
    alg.Abides answers (OnInstance D) (fun out => ∀ c ∈ out,
      let m : MForm F (SST ν) := ⟨decodeTableauForm θ e c.1, decodeTableauForm θ e c.2.1, c.2.2⟩
      (U.weylN ν).IsMajorized m ∧ m.G = (m.s : F) • (U.weylN ν).T ∧
      (∀ Ω, (∀ a, (major a).logBound ≤ Ω) →
        m.logBound ≤ Ω/2 + Real.log (periodSquareLoss (n*p) n ν)) ∧
      TotLe (((3 / 10 * m.s : ℚ) : F) • (U.weylN ν).T) ((dimV ν : F) • m.φ) ∧
      TotLe ((dimV ν : F) • m.φ) ((m.s : F) • (U.weylN ν).T)) ∧
    alg.prob gauss (· = none) ≤ 1/4 := by
  classical
  let wide := n*p
  let C := rootFiltered (ν := ν) U (varpi Path.R F)
  let H₀ := (U.weylN ν).T
  let H := tableWrittenWeylMetric T one x.2 ν e
  let ρ := writtenSquareTolerances wide n ν (fun a => (major a).s)
  let X := nearX (∑ a, ρ a)
  let Y := ((X/2 : ℚ) : F) • H₀
  let trial := smoothSquareTrial p T one x e f ((X/2 : ℚ) • H) G ρ
  let l : List (Path ν ν) := Finset.univ.sort
  let decode (a : Path ν ν) (row : Fin (s a) → Fin n → ℚ) (i : SST a.shape) :=
    θ.equivFun.symm (row ((f a).symm i))
  have hn : 0 < n := by rw [← Fintype.card_fin n, ← finrank_eq_card_basis θ]; exact finrank_pos
  have widePos : 0 < wide := Nat.mul_pos hn (NeZero.pos p)
  have dim : r = dimV ν := (Fintype.card_fin r).symm.trans ((Fintype.card_congr e).trans (dimV_eq_card ν).symm)
  have nf : n = finrank ℚ F := (Fintype.card_fin n).symm.trans (finrank_eq_card_basis θ).symm
  have ρ₀ (a : Path ν ν) := writtenSquareTolerance_spec wide n (mRoot δ ν.cols) hn
    (zero_lt_one.trans_le (one_le_mRoot δ ν.cols)) a (good a).s_pos
  have ρpos (a : Path ν ν) : 0 < ρ a := by
    apply (Rat.cast_pos (K := ℝ)).1
    apply lt_of_lt_of_le _ (ρ₀ a).1
    have hm : (0 : ℝ) < mRoot δ ν.cols := by exact_mod_cast (zero_lt_one.trans_le (one_le_mRoot δ ν.cols))
    have hl : 0 < Real.log (20 * n * (mRoot δ ν.cols : ℝ)) := by
      apply Real.log_pos
      have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hm' : (1 : ℝ) ≤ mRoot δ ν.cols := by exact_mod_cast one_le_mRoot δ ν.cols
      nlinarith only [mul_le_mul hn' hm' (by norm_num : (0 : ℝ) ≤ 1) (by positivity : (0 : ℝ) ≤ n)]
    unfold latticeRoundingTheta
    exact mul_pos (mul_pos (by positivity) (Real.sqrt_pos.2 (Rat.cast_pos.2 (good a).s_pos))) (epsRoot_pos a)
  have xnear : Near X (16 * ∑ a, (ρ a : ℝ)) := by
    have hSum : 0 < (∑ a, ρ a : ℚ) := Finset.sum_pos (fun a _ => ρpos a) Finset.univ_nonempty
    have h : Near X (16 * (∑ a, ρ a : ℚ)) :=
      simeq_spec (mul_pos (by norm_num) (Rat.cast_pos.2 hSum))
    simpa using h
  have metric : H.map θ.equivFun.symm = H₀.submatrix e e := by
    have eq := tableWrittenWeylMetric_eq hT one hOne x.2 ν e
    rw [primePowerLatDataMetric_eq x U hx v₀] at eq
    exact eq
  have scaled (c : ℚ) : (c • H).map θ.equivFun.symm = ((c : F) • H₀).submatrix e e := by
    apply Matrix.ext
    intro i j
    change θ.equivFun.symm (c • H i j) = (c : F) * H₀ (e i) (e j)
    rw [map_smul, Rat.smul_def]
    exact congrArg (fun z => (c : F)*z) (congrFun₂ metric i j)
  have localSpec (a : Path ν ν) (_ : a ∈ (Finset.univ : Finset (Path ν ν)))
      (χ : WrittenSquareFunctionals n s) (ans : AllowedAnswers SamplingAndCoins) :
      (trial a χ).Asks ans (OnInstance D) ∧
      (trial a χ).Sure ans (fun o => ∀ u ∈ o, (C.L a).Rounded (C.hatLift a)
        (fromBlocks H₀ 0 0 H₀) (ρ a) ((2⁻¹ : F) • C.center Finset.univ Y (fun b => decode b (χ b)) a) (decode a u)) ∧
      (trial a χ).prob gauss (· = none) ≤ 1/2 := by
    apply smoothSquareTrial_spec hz B₀ hB₀ hT one hOne x U hx v₀ e f
      _ Y (scaled _) G ρ a χ (major a) (bound a) (good a) (a₀ a) (aG a) _ ans
    rw [← nf]
    exact (ρ₀ a).1
  obtain ⟨run, pr⟩ := filteredRoundingLoop_spec C H₀ Y ρ Finset.univ l
    (fun a => Finset.mem_sort (· ≤ ·)) Finset.univ.sortedLT_sort.pairwise decode
    (fun _ _ _ => 0) trial answers D localSpec
  have proj : IsProj U (Path.R (ν := ν) (ν' := ν)) (varpi Path.R F) :=
    isProj_varpi (decompHyp_path ν ν).hom U
  have post (χ : WrittenSquareFunctionals n s)
      (pass : C.Passed H₀ Finset.univ ρ Y (fun a => decode a (χ a))) :
      let B := writtenSquareRounded e f χ
      let b := 5/4 * X * (r : ℚ)
      let m : MForm F (SST ν) :=
        ⟨decodeTableauForm θ e (B+Bᵀ), decodeTableauForm θ e (b • H), b⟩
      (U.weylN ν).IsMajorized m ∧ m.G = (m.s : F) • H₀ ∧
      (∀ Ω, (∀ a, (major a).logBound ≤ Ω) → m.logBound ≤ Ω/2 + Real.log (periodSquareLoss wide n ν)) ∧
      TotLe (((3 / 10 * m.s : ℚ) : F) • H₀) ((dimV ν : F) • m.φ) ∧
      TotLe ((dimV ν : F) • m.φ) ((m.s : F) • H₀) := by
    intro B b m
    let : (U.weyl ν).lat.Full := (U.weylN ν).full
    obtain ⟨integral,lo,hi⟩ := (valid_rootFiltered U proj).sqrt (U.weyl ν).over ρpos
      (by exact_mod_cast xnear.le) pass
    have gram : m.G = (b : F) • H₀ := decodeTableauForm_of_matrix θ e (scaled b)
    have form : m.φ = C.sqrtForm (fun a => decode a (χ a)) :=
      decodeTableauForm_of_matrix θ e (writtenSquareRounded_eq U θ e f χ)
    have bs : b = 5/4 * X * dimV ν := by rw [← dim]
    obtain ⟨maj, compare⟩ := ofForm_spec U (Rat.cast_pos.1 xnear.pos) integral lo hi bs
    have comparison :
        TotLe (((3 / 10 * m.s : ℚ) : F) • H₀) ((dimV ν : F) • m.φ) ∧
          TotLe ((dimV ν : F) • m.φ) ((m.s : F) • H₀) := by
      rw [form]
      exact compare
    refine ⟨?_, gram, ?_, comparison⟩
    · have equal : m = .ofForm (C.sqrtForm (fun a => decode a (χ a))) H₀ b := by
        change MForm.mk m.φ m.G m.s = _
        rw [gram, form]
        rfl
      exact equal ▸ maj
    · intro Ω hΩ
      have le := periodSquareScale_le wide n hn hν (fun a => (major a).s) (fun a => (good a).s_pos) Ω hΩ X xnear
      have bcast : (b : ℝ) = 5/4 * X * dimV ν := by rw [bs]; push_cast; norm_num
      have positive : (0 : ℝ) < b := Rat.cast_pos.2 maj.s_pos
      change Real.log (b : ℝ) ≤ _
      rw [bcast] at positive ⊢
      exact (Real.log_le_log positive le).trans_eq (by
        rw [Real.log_mul (periodSquareLoss_pos wide n ν widePos hn).ne' (Real.exp_pos _).ne', Real.log_exp, add_comm])
  unfold smoothSquare
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro o out c mem
    obtain ⟨χ,accepted,done⟩ := Alg.out_andThen.1 ((Option.mem_def.mp mem) ▸ out)
    have eq := Option.some.inj (Alg.out_step.1 done)
    subst c
    exact post χ (run.sure _ accepted χ rfl)
  · exact run.asks.andThen fun _ _ => Alg.Asks.step
  · refine (Alg.prob_andThen (r' := 0) pr ?_).trans_eq (add_zero _)
    intro a _
    exact (Alg.prob_eq_zero (ans := gauss.ans)
      (fun y hy eq => Option.some_ne_none _ ((Alg.out_step.1 hy).symm.trans eq))).le

end PrimeFiltration
