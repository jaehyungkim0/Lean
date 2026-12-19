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
/-- Record the two-sided comparison in the accepted square-root form.
The scheduler's ordinary root invariant uses only majorization and the
comparison metric. The relative lift also uses this lower bound. -/
theorem writtenSquare_comparison (hz : IsPrimitiveRoot ζ p)
    (pres : IsPeriodPresentation ζ F θ A) (size : ∀ i, (A i).card = finrank F K)
    (realField : ∀ w : F →+* ℂ, ∃ v : F →+* ℝ, w = Complex.ofRealHom.comp v)
    (x : WrittenLattice n δ) (U : LatData F (Fin δ)) (hx : IsEncodingOf θ x U.lat)
    (v₀ : Place F) (hδ : 0 < δ) (e : Fin r ≃ SST ν)
    (f : (a : Path ν ν) → Fin (s a) ≃ SST a.shape) (G : WrittenSquareMajorants n s)
    (major : (a : Path ν ν) → MForm F (SST a.shape))
    (bound : ∀ a, s a*n ≤ D) (good : ∀ a, (U.weylN a.shape).IsMajorized (major a))
    (a₀ : ∀ a, (G a).1.map θ.equivFun.symm = (major a).φ.submatrix (f a) (f a))
    (aG : ∀ a, (G a).2.map θ.equivFun.symm = (major a).G.submatrix (f a) (f a))
    (answers : AllowedAnswers SamplingAndCoins) :
    let alg := writtenSquare p (writeCells A) x e f G (fun a => (major a).s)
    alg.Sure answers (fun out => ∀ c ∈ out,
      let φ := decodeTableauForm θ e c.1
      let T := (U.weylN ν).T
      TotLe (((3 / 10 * c.2.2 : ℚ) : F) • T) ((dimV ν : F) • φ) ∧
        TotLe ((dimV ν : F) • φ) ((c.2.2 : F) • T)) := by
  dsimp only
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
  obtain ⟨run, _⟩ := filteredRoundingLoop_spec C T Y ρ Finset.univ l
    (fun a => Finset.mem_sort (· ≤ ·)) Finset.univ.sortedLT_sort.pairwise decode
    (fun _ _ _ => 0) trial answers D localSpec
  have proj : IsProj U (Path.R (ν := ν) (ν' := ν)) (varpi Path.R F) :=
    isProj_varpi (decompHyp_path ν ν).hom U
  have compare (χ : WrittenSquareFunctionals n s)
      (pass : C.Passed T Finset.univ ρ Y (fun a => decode a (χ a))) :
      let B := writtenSquareRounded e f χ
      let b := 5/4 * X * (r : ℚ)
      let φ := decodeTableauForm θ e (B+Bᵀ)
      TotLe (((3 / 10 * b : ℚ) : F) • T) ((dimV ν : F) • φ) ∧
        TotLe ((dimV ν : F) • φ) ((b : F) • T) := by
    intro B b φ
    let : (U.weyl ν).lat.Full := (U.weylN ν).full
    obtain ⟨integral,lo,hi⟩ := (valid_rootFiltered U proj).sqrt (U.weyl ν).over ρpos
      (by exact_mod_cast xnear.le) pass
    have form : φ = C.sqrtForm (fun a => decode a (χ a)) :=
      decodeTableauForm_of_matrix θ e (writtenSquareRounded_eq U θ e f χ)
    have bs : b = 5/4 * X * dimV ν := by rw [← dim]
    rw [form]
    exact (ofForm_spec U (Rat.cast_pos.1 xnear.pos) integral lo hi bs).2
  unfold writtenSquare
  rw [readPeriodCells_write]
  intro o out c mem
  obtain ⟨χ,accepted,done⟩ := Alg.out_andThen.1 ((Option.mem_def.mp mem) ▸ out)
  have eq := Option.some.inj (Alg.out_step.1 done)
  subst c
  exact compare χ (run.sure _ accepted χ rfl)

end PrimeFiltration.OneField
