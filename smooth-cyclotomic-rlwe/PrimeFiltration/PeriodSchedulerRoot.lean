import PrimeFiltration.PeriodComputedShapeModel
import PrimeFiltration.PeriodSchedulerCalibration
import PrimeFiltration.PeriodSquareSpec

namespace PrimeFiltration.OneField

open QL QL.P01 QL.Approx QL.Boot QL.Shape Matrix Module NumberField
open scoped ENNReal

/-- The root request reads exactly the majorants indexed by the scheduler's
paths. The two matrices and the scale are passed to the written square root. -/
noncomputable def periodSchedulerRoot [Part3.Apps] [Pow2Rule] {n δ : ℕ} (p : ℕ)
    (cells : List (List ℕ)) (x : WrittenLattice n δ) (ν : Shape δ)
    (children : (a : Path ν ν) → WrittenNormalizedMajorant n (writtenShapeRank a.shape)) :
    Alg SamplingAndCoins (Option (WrittenNormalizedMajorant n (writtenShapeRank ν))) :=
  writtenSquare p cells x (Enumeration.equiv (SST ν)) (fun a => Enumeration.equiv (SST a.shape))
    (fun a => ((children a).1, (children a).2.1)) (fun a => (children a).2.2)

variable {p n δ D : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ F} {A : Fin n → Finset (ZMod p)} [IsTotallyReal F]

set_option maxHeartbeats 2350000 in
theorem periodSchedulerRoot_spec [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]
    {η : ℝ} {Θ : ℚ} (P : Setting Const.boot (periodCalibration p n) δ η)
    (calibration : P.cQ = 22 * Real.log Θ)
    (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ F θ A)
    (size : ∀ i, (A i).card = finrank F K)
    (realField : ∀ w : F →+* ℂ, ∃ v : F →+* ℝ, w = Complex.ofRealHom.comp v)
    (U : LatData F (Fin δ)) (x : WrittenLattice n δ) (hx : IsEncodingOf θ x U.lat) (v₀ : Place F)
    (ν : Shape δ) (children : (a : Path ν ν) → WrittenNormalizedMajorant n (writtenShapeRank a.shape))
    (budget : ∀ a : Path ν ν, writtenShapeRank a.shape * n ≤ D)
    (answers : AllowedAnswers SamplingAndCoins) :
    let X := periodComputedShapeModel P calibration hz pres size realField U x hx v₀
    X.RootOk ⟨ν,children⟩ →
    let run := periodSchedulerRoot p (writeCells A) x ν children
    run.Abides answers (OnInstance D) (fun out => ∀ c ∈ out, X.rootAns ⟨ν,children⟩ c) ∧
      run.prob gauss (· = none) ≤ 1/4 := by
  intro X root run
  let major a := (decodeWeylMajorant θ ⟨(a : Path ν ν).shape, children a⟩).2
  let e := Enumeration.equiv (SST ν)
  let f (a : Path ν ν) := Enumeration.equiv (SST a.shape)
  have good (a : Path ν ν) : (U.weylN a.shape).IsMajorized (major a) := root.2.2 a
  have φ (a : Path ν ν) : (children a).1.map θ.equivFun.symm = (major a).φ.submatrix (f a) (f a) := by
    ext i j
    simp [major, decodeWeylMajorant, decodeTableauForm, f]
  have G (a : Path ν ν) : (children a).2.1.map θ.equivFun.symm = (major a).G.submatrix (f a) (f a) := by
    ext i j
    simp [major, decodeWeylMajorant, decodeTableauForm, f]
  obtain ⟨spec,fail⟩ := writtenSquare_spec hz pres size realField x U hx v₀ (two_pos.trans_le P.two_le_δ)
    root.1 e f (fun a => ((children a).1,(children a).2.1)) major budget good φ G answers
  refine ⟨⟨?_,spec.asks⟩,fail⟩
  intro out hout c hc _
  obtain ⟨hm, hg, log⟩ := spec.sure out hout c hc
  refine ⟨hm,hg,?_⟩
  intro Ω hΩ
  have hn : 0 < n := by rw [← Fintype.card_fin n, ← finrank_eq_card_basis θ]; exact finrank_pos
  have loss := periodSquareLoss_calibration (Fact.out : p.Prime).pos hn ν
  change (decodeWeylMajorant θ ⟨ν,c⟩).2.logBound ≤
    Ω / 2 + theta0 (periodCalibration p n) + zErr Const.Cz δ ν.cols
  have first : (decodeWeylMajorant θ ⟨ν,c⟩).2.logBound ≤ Ω/2 + Real.log (periodSquareLoss p n ν) :=
    log Ω hΩ
  exact first.trans (by linarith only [loss])

end PrimeFiltration.OneField
