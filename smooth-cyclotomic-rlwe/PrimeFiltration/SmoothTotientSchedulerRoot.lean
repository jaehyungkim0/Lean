import PrimeFiltration.TableShapeModel
import PrimeFiltration.PrimePowerSchedulerBudget
import PrimeFiltration.SmoothTotientSquare
import PrimeFiltration.PeriodSchedulerRoot
import PrimeFiltration.PeriodDyadicRootComparison

namespace PrimeFiltration

open QL QL.P01 QL.Approx QL.Boot QL.Shape Matrix Module NumberField OneField
open scoped ENNReal

/-- The root request reads exactly the majorants indexed by the scheduler's
paths. The two matrices and the scale are passed to the written square root. -/
noncomputable def smoothSchedulerRoot [Part3.Apps] [Pow2Rule] {n δ : ℕ} (p : ℕ)
    (T : Fin n → Fin n → Fin n → ℚ) (one : Fin n → ℚ) (x : WrittenLattice n δ) (ν : Shape δ)
    (children : (a : Path ν ν) → WrittenNormalizedMajorant n (writtenShapeRank a.shape)) :
    Alg SamplingAndCoins (Option (WrittenNormalizedMajorant n (writtenShapeRank ν))) :=
  smoothSquare p T one x (Enumeration.equiv (SST ν)) (fun a => Enumeration.equiv (SST a.shape))
    (fun a => ((children a).1, (children a).2.1)) (fun a => (children a).2.2)

variable {p cap n δ D : ℕ} [NeZero p] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ F}
    {T : Fin n → Fin n → Fin n → ℚ} [IsTotallyReal F]

set_option maxHeartbeats 2350000 in
theorem smoothSchedulerRoot_spec [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]
    {η : ℝ} {Θ : ℚ} (P : Setting Const.boot (primePowerCalibration cap p n) δ η)
    (calibration : P.cQ = 22 * Real.log Θ)
    (hz : IsPrimitiveRoot ζ p)
    (B₀ : Basis (Fin n) ℤ (𝓞 F)) (hB₀ : ∀ i, (B₀ i : F) = θ i)
    (short : ∀ (v : Place F) j, |v (θ j)| ≤ (p : ℝ)) (degree : n ≤ p)
    (hT : IsMultiplicationTable θ T) (one : Fin n → ℚ) (hOne : θ.equivFun.symm one = 1)
    (U : LatData F (Fin δ)) (x : WrittenLattice n δ) (hx : IsEncodingOf θ x U.lat) (v₀ : Place F)
    (ν : Shape δ) (children : (a : Path ν ν) → WrittenNormalizedMajorant n (writtenShapeRank a.shape))
    (budget : ∀ a : Path ν ν, writtenShapeRank a.shape * n ≤ D)
    (answers : AllowedAnswers SamplingAndCoins) :
    let X := tableComputedShapeModel P calibration (m₁ := n*p) (by
      intro v
      exact (Finset.sum_le_sum (fun j _ => short v j)).trans_eq (by simp)) B₀ hB₀ hT one hOne U x hx v₀
    X.RootOk ⟨ν,children⟩ →
    let run := smoothSchedulerRoot p T one x ν children
    run.Abides answers (OnInstance D) (fun out => ∀ c ∈ out, X.rootAns ⟨ν,children⟩ c ∧
      PeriodRootComparison θ U (ν := ν) c) ∧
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
  obtain ⟨spec,fail⟩ := smoothSquare_spec hz B₀ hB₀ hT one hOne x U hx v₀
    root.1 e f (fun a => ((children a).1,(children a).2.1)) major budget good φ G answers
  refine ⟨⟨?_,spec.asks⟩,fail⟩
  intro out hout c hc
  obtain ⟨hm, hg, log, comparison⟩ := spec.sure out hout c hc
  refine ⟨fun _ => ⟨hm, hg, ?_⟩, comparison⟩
  intro Ω hΩ
  have hn : 0 < n := by rw [← Fintype.card_fin n, ← finrank_eq_card_basis θ]; exact finrank_pos
  have pp := NeZero.pos p
  have bound : n*p ≤ p^3 := (Nat.mul_le_mul_right p degree).trans (by
    rw [← pow_two]
    exact Nat.pow_le_pow_right pp (by decide))
  have loss := primePowerSquareLoss_calibration (b := cap) (Nat.mul_pos hn pp) hn bound ν
  change (decodeWeylMajorant θ ⟨ν,c⟩).2.logBound ≤
    Ω / 2 + theta0 (primePowerCalibration cap p n) + zErr Const.Cz δ ν.cols
  have first : (decodeWeylMajorant θ ⟨ν,c⟩).2.logBound ≤ Ω/2 + Real.log (periodSquareLoss (n*p) n ν) :=
    log Ω hΩ
  exact first.trans (by linarith only [loss])

end PrimeFiltration
