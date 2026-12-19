import PrimeFiltration.SmoothTotientRoundingTrial
import PrimeFiltration.PrimePowerWeylSharpBasis
import PrimeFiltration.TableWrittenWeyl
import PrimeFiltration.PeriodQuadricFlagFunctional

namespace PrimeFiltration

open QL QL.P01 QL.Shape QL.Square QL.Descent Matrix Module NumberField OneField
open scoped ENNReal

variable {n δ g j r u : ℕ}

/-- One written Gaussian attempt to round the actual initial flag
functional, with the lower Weyl metric as the comparison metric. -/
noncomputable def smoothQuadricFlagFunctional (p : ℕ) (T : Fin n → Fin n → Fin n → ℚ) (one : Fin n → ℚ) (x : WrittenLattice n δ)
    (e : Fin r ≃ SST ((2*j) • ω δ g)) (f : Fin u ≃ SST (j • ω δ g)) (I : ℚ)
    (a₀ G : Matrix (Fin r) (Fin r) (Fin n → ℚ)) :
    Alg SamplingAndCoins (Option (Fin r → Fin n → ℚ)) :=
  let E := writtenSharpLatticeBasis (writtenSharpLatticeRows T (primePowerSharpRows T)
    (tableWrittenWeylLattice T one x ((2*j) • ω δ g) e))
  let H := tableWrittenWeylMetric T one x.2 (j • ω δ g) f
  let c := I • writtenTableauPsiZero (writtenTableauInclusion e f) H
  smoothLatticeRoundingAlg p T E a₀ G c (rationalTableauFlagLift e f) ((I/4 : ℚ) • H)


variable {p D : ℕ} [NeZero p] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {E : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ E}
    {T : Fin n → Fin n → Fin n → ℚ} [IsTotallyReal E]
variable [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]

set_option maxHeartbeats 1600000 in
theorem smoothQuadricFlagFunctional_spec (hz : IsPrimitiveRoot ζ p)
    (B₀ : Basis (Fin n) ℤ (𝓞 E)) (hB₀ : ∀ i, (B₀ i : E) = θ i)
    (hT : IsMultiplicationTable θ T) (one : Fin n → ℚ) (hOne : θ.equivFun.symm one = 1)
    (x : WrittenLattice n δ) (U : LatData E (Fin δ)) (hx : IsEncodingOf θ x U.lat)
    (v₀ : Place E) (hg : g ∈ Set.Ioo 0 δ) (hj : 2 ≤ j)
    (e : Fin r ≃ SST ((2*j) • ω δ g)) (f : Fin u ≃ SST (j • ω δ g))
    (I : ℚ) (a₀ G : Matrix (Fin r) (Fin r) (Fin n → ℚ))
    (major : MForm E (SST ((2*j) • ω δ g))) (bound : r*n ≤ D)
    (good : (calculus U hg j).L.IsMajorized major)
    (ha₀ : a₀.map θ.equivFun.symm = major.φ.submatrix e e)
    (hG : G.map θ.equivFun.symm = major.G.submatrix e e)
    (hI : let C := calculus U hg j
      latticeRoundingTheta (n*p) (finrank ℚ E) C.nZ * Real.sqrt major.s * 2^C.t ≤ (I/4 : ℚ))
    (answers : AllowedAnswers SamplingAndCoins) :
    let C := calculus U hg j
    let trial := smoothQuadricFlagFunctional p T one x e f I a₀ G
    trial.Abides answers (OnInstance D) (fun o => ∀ χ ∈ o,
      C.L.Rounded C.lift₀ C.L'.T (I/4) ((I : E) • C.psi₀)
        (fun t => θ.equivFun.symm (χ (e.symm t)))) ∧ trial.prob gauss (· = none) ≤ 1/2 := by
  let C := calculus U hg j
  let B := writtenSharpLatticeBasis (writtenSharpLatticeRows T (primePowerSharpRows T)
    (tableWrittenWeylLattice T one x ((2*j) • ω δ g) e))
  let H := tableWrittenWeylMetric T one x.2 (j • ω δ g) f
  let c := I • writtenTableauPsiZero (writtenTableauInclusion e f) H
  let S := reindexNLat C.L e
  let : S.toHermitianLattice.Full := S.full
  have hb : IsZBasis (sharpMod S.carrierModule) (fun a i => θ.equivFun.symm (B a i)) :=
    primePowerWeylSharpBasis_decode hT B₀ hB₀ x U hx ((2*j) • ω δ g) e
  have metric : H.map θ.equivFun.symm = C.L'.T.submatrix f f := by
    have eq := tableWrittenWeylMetric_eq hT one hOne x.2 (j • ω δ g) f
    rw [primePowerLatDataMetric_eq x U hx v₀] at eq
    exact eq
  have hn : 0 < n := by
    rw [← Fintype.card_fin n, ← Module.finrank_eq_card_basis θ]
    exact finrank_pos
  have hr : 0 < r := (e.symm (ssTop _)).pos
  have hcap : (((I/4 : ℚ) • H).map θ.equivFun.symm) = ((I/4 : ℚ) : E) • C.L'.T.submatrix f f := by
    apply Matrix.ext
    intro i j
    change θ.equivFun.symm ((I/4 : ℚ) • H i j) = ((I/4 : ℚ) : E) * C.L'.T (f i) (f j)
    rw [map_smul, Rat.smul_def]
    exact congrArg _ (congrFun₂ metric i j)
  have hc : (fun a => θ.equivFun.symm (c a)) ∘ e.symm = (I : E) • C.psi₀ := by
    funext a
    change θ.equivFun.symm (I • writtenTableauPsiZero (writtenTableauInclusion e f) H (e.symm a)) =
      (I : E) * C.psi₀ a
    rw [map_smul, Rat.smul_def, writtenTableauPsiZero_eq U hg θ e f H metric, e.apply_symm_apply]
  have data := reindexNLat_roundingData C.L C.lift₀ C.L'.T e f (valid_calculus U hg j hj).net
  have nf : finrank ℚ E = n := by simpa using finrank_eq_card_basis θ
  have ok := smoothLatticeRoundingAlg_spec hz hT (Nat.mul_pos hr hn)
    (reindexNLat_isMajorized C.L e major good) B hb a₀ G ha₀ hG c (rationalTableauFlagLift e f)
    ((I/4 : ℚ) • H) (rationalTableauFlagLift_eq U hg e f) data hcap (by simpa only [nf, show (reindexMForm major e).s = major.s from rfl] using hI) answers
  dsimp only [smoothQuadricFlagFunctional]
  refine ⟨⟨?_,ok.1.mono (OnInstance.mono bound)⟩,ok.2.1⟩
  intro opt out χ mem
  have cert := ok.2.2 opt out χ mem
  have converted := reindexNLat_rounded C.L C.lift₀ C.L'.T e f cert
  rw [hc] at converted
  exact converted

end PrimeFiltration
