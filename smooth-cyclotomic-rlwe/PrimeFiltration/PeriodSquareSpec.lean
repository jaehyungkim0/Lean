import PrimeFiltration.PeriodSquareProgram
import PrimeFiltration.PeriodSquareQuality
import PrimeFiltration.PeriodQuadricLowData

namespace PrimeFiltration.OneField

open QL QL.P01 QL.Shape QL.Square QL.Maps Matrix Module NumberField
open scoped ENNReal

variable {p n δ r D : ℕ} {ν : Shape δ} {s : Path ν ν → ℕ} [Fact p.Prime]
    {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
    {ζ : K} {F : IntermediateField ℚ K} {θ : Basis (Fin n) ℚ F} {A : Fin n → Finset (ZMod p)}
    [IsTotallyReal F] [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]

set_option maxHeartbeats 2100000 in
/-- A successful written square-root returns an integral form majorized
by a multiple of the metric, with a half-logarithmic bound and explicit loss. -/
theorem writtenSquare_spec (hz : IsPrimitiveRoot ζ p)
    (pres : IsPeriodPresentation ζ F θ A) (size : ∀ i, (A i).card = finrank F K)
    (realField : ∀ w : F →+* ℂ, ∃ v : F →+* ℝ, w = Complex.ofRealHom.comp v)
    (x : WrittenLattice n δ) (U : LatData F (Fin δ)) (hx : IsEncodingOf θ x U.lat)
    (v₀ : Place F) (hδ : 0 < δ) (hν : ν ≠ 0) (e : Fin r ≃ SST ν)
    (f : (a : Path ν ν) → Fin (s a) ≃ SST a.shape) (G : WrittenSquareMajorants n s)
    (major : (a : Path ν ν) → MForm F (SST a.shape))
    (bound : ∀ a, s a*n ≤ D) (good : ∀ a, (U.weylN a.shape).IsMajorized (major a))
    (a₀ : ∀ a, (G a).1.map θ.equivFun.symm = (major a).φ.submatrix (f a) (f a))
    (aG : ∀ a, (G a).2.map θ.equivFun.symm = (major a).G.submatrix (f a) (f a))
    (answers : AllowedAnswers SamplingAndCoins) :
    let alg := writtenSquare p (writeCells A) x e f G (fun a => (major a).s)
    alg.Abides answers (OnInstance D) (fun out => ∀ c ∈ out,
      let m : MForm F (SST ν) := ⟨decodeTableauForm θ e c.1, decodeTableauForm θ e c.2.1, c.2.2⟩
      (U.weylN ν).IsMajorized m ∧ m.G = (m.s : F) • (U.weylN ν).T ∧
      (∀ Ω, (∀ a, (major a).logBound ≤ Ω) →
        m.logBound ≤ Ω/2 + Real.log (periodSquareLoss p n ν))) ∧
    alg.prob gauss (· = none) ≤ 1/4 := by
  classical
  let C := rootFiltered (ν := ν) U (varpi Path.R F)
  let T := (U.weylN ν).T
  let table := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
  let H := writtenWeylMetric table x.2 ν e
  let ρ := writtenSquareTolerances p n ν (fun a => (major a).s)
  let X := nearX (∑ a, ρ a)
  let Y := ((X/2 : ℚ) : F) • T
  let trial := writtenSquareTrial p (writeCells A) x e f ((X/2 : ℚ) • H) G ρ
  let l : List (Path ν ν) := Finset.univ.sort
  let decode (a : Path ν ν) (row : Fin (s a) → Fin n → ℚ) (i : SST a.shape) :=
    θ.equivFun.symm (row ((f a).symm i))
  have hn : 0 < n := by rw [← Fintype.card_fin n, ← finrank_eq_card_basis θ]; exact finrank_pos
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have dim : r = dimV ν := (Fintype.card_fin r).symm.trans ((Fintype.card_congr e).trans (dimV_eq_card ν).symm)
  have nf : n = finrank ℚ F := (Fintype.card_fin n).symm.trans (finrank_eq_card_basis θ).symm
  have ρ₀ (a : Path ν ν) := writtenSquareTolerance_spec p n (mRoot δ ν.cols) hn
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
  have metric : H.map θ.equivFun.symm = T.submatrix e e := by
    have eq := writtenWeylMetric_eq hz pres size x.2 ν e
    dsimp only at eq
    rw [writtenLatDataMetric_eq x U hx v₀] at eq
    exact eq
  have scaled (c : ℚ) : (c • H).map θ.equivFun.symm = ((c : F) • T).submatrix e e := by
    apply Matrix.ext
    intro i j
    change θ.equivFun.symm (c • H i j) = (c : F) * T (e i) (e j)
    rw [map_smul, Rat.smul_def]
    exact congrArg (fun z => (c : F)*z) (congrFun₂ metric i j)
  have localSpec (a : Path ν ν) (_ : a ∈ (Finset.univ : Finset (Path ν ν)))
      (χ : WrittenSquareFunctionals n s) (ans : AllowedAnswers SamplingAndCoins) :
      (trial a χ).Asks ans (OnInstance D) ∧
      (trial a χ).Sure ans (fun o => ∀ u ∈ o, (C.L a).Rounded (C.hatLift a)
        (fromBlocks T 0 0 T) (ρ a) ((2⁻¹ : F) • C.center Finset.univ Y (fun b => decode b (χ b)) a) (decode a u)) ∧
      (trial a χ).prob gauss (· = none) ≤ 1/2 := by
    apply writtenSquareTrial_spec hz pres size realField x U hx v₀ hδ e f
      _ Y (scaled _) G ρ a χ (major a) (bound a) (good a) (a₀ a) (aG a) _ ans
    rw [← nf]
    exact (ρ₀ a).1
  obtain ⟨run, pr⟩ := filteredRoundingLoop_spec C T Y ρ Finset.univ l
    (fun a => Finset.mem_sort (· ≤ ·)) Finset.univ.sortedLT_sort.pairwise decode
    (fun _ _ _ => 0) trial answers D localSpec
  have proj : IsProj U (Path.R (ν := ν) (ν' := ν)) (varpi Path.R F) :=
    isProj_varpi (decompHyp_path ν ν).hom U
  have post (χ : WrittenSquareFunctionals n s)
      (pass : C.Passed T Finset.univ ρ Y (fun a => decode a (χ a))) :
      let B := writtenSquareRounded e f χ
      let b := 5/4 * X * (r : ℚ)
      let m : MForm F (SST ν) :=
        ⟨decodeTableauForm θ e (B+Bᵀ), decodeTableauForm θ e (b • H), b⟩
      (U.weylN ν).IsMajorized m ∧ m.G = (m.s : F) • T ∧
      (∀ Ω, (∀ a, (major a).logBound ≤ Ω) → m.logBound ≤ Ω/2 + Real.log (periodSquareLoss p n ν)) := by
    intro B b m
    let : (U.weyl ν).lat.Full := (U.weylN ν).full
    obtain ⟨integral,lo,hi⟩ := (valid_rootFiltered U proj).sqrt (U.weyl ν).over ρpos
      (by exact_mod_cast xnear.le) pass
    have gram : m.G = (b : F) • T := decodeTableauForm_of_matrix θ e (scaled b)
    have form : m.φ = C.sqrtForm (fun a => decode a (χ a)) :=
      decodeTableauForm_of_matrix θ e (writtenSquareRounded_eq U θ e f χ)
    have bs : b = 5/4 * X * dimV ν := by rw [← dim]
    have maj := (ofForm_spec U (Rat.cast_pos.1 xnear.pos) integral lo hi bs).1
    refine ⟨?_,gram,?_⟩
    · have equal : m = .ofForm (C.sqrtForm (fun a => decode a (χ a))) T b := by
        change MForm.mk m.φ m.G m.s = _
        rw [gram, form]
        rfl
      exact equal ▸ maj
    · intro Ω hΩ
      have le := periodSquareScale_le p n hn hν (fun a => (major a).s) (fun a => (good a).s_pos) Ω hΩ X xnear
      have bcast : (b : ℝ) = 5/4 * X * dimV ν := by rw [bs]; push_cast; norm_num
      have positive : (0 : ℝ) < b := Rat.cast_pos.2 maj.s_pos
      change Real.log (b : ℝ) ≤ _
      rw [bcast] at positive ⊢
      exact (Real.log_le_log positive le).trans_eq (by
        rw [Real.log_mul (periodSquareLoss_pos p n ν hp hn).ne' (Real.exp_pos _).ne', Real.log_exp, add_comm])
  unfold writtenSquare
  rw [readPeriodCells_write]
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

end PrimeFiltration.OneField
