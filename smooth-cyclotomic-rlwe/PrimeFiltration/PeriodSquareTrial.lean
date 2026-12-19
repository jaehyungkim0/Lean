import PrimeFiltration.PeriodSquareCenter
import PrimeFiltration.PeriodTableauRoundingTrialSpec

namespace PrimeFiltration.OneField

open QL QL.P01 QL.Shape QL.Square QL.Maps Matrix Module NumberField
open scoped ENNReal

variable {n δ r : ℕ} {ν : Shape δ} {s : Path ν ν → ℕ}

abbrev WrittenSquareFunctionals (n : ℕ) (s : Path ν ν → ℕ) :=
  (a : Path ν ν) → Fin (s a) → Fin n → ℚ

abbrev WrittenSquareMajorants (n : ℕ) (s : Path ν ν → ℕ) :=
  (a : Path ν ν) → WrittenCovariance (n := n) (r := s a) × WrittenCovariance (n := n) (r := s a)

/-- One period-coordinate instance of rounding on a square-root path. -/
noncomputable def writtenSquareTrial (p : ℕ) (cells : List (List ℕ))
    (x : WrittenLattice n δ) (e : Fin r ≃ SST ν)
    (f : (a : Path ν ν) → Fin (s a) ≃ SST a.shape)
    (X : WrittenCovariance (n := n) (r := r)) (G : WrittenSquareMajorants n s) (ρ : Path ν ν → ℚ)
    (a : Path ν ν) (χ : WrittenSquareFunctionals n s) :
    Alg SamplingAndCoins (Option (Fin (s a) → Fin n → ℚ)) :=
  let T := periodMultiplicationTable p (readPeriodCells n cells)
  let D := Matrix.of (periodSharpRows p n cells)
  let E := writtenSharpLatticeBasis
    (writtenSharpLatticeRows T D (writtenWeylLattice T x a.shape (f a)))
  let H := writtenWeylMetric T x.2 ν e
  let L := rationalSquareRoundingLift a e (f a)
  let c := writtenFilteredCenter Finset.univ X (fun b => rationalSquareRoundingTheta b e (f b))
    (fun b => rationalSquareRoundingComp b e (f b)) χ a
  writtenLatticeRoundingAlg p T E (G a).1 (G a).2 c L (writtenRoundingCap (ρ a) H)

variable {p D : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ F} {A : Fin n → Finset (ZMod p)} [IsTotallyReal F]

set_option maxHeartbeats 1250000 in
theorem writtenSquareTrial_spec (hz : IsPrimitiveRoot ζ p)
    (pres : IsPeriodPresentation ζ F θ A) (size : ∀ i, (A i).card = finrank F K)
    (realField : ∀ w : F →+* ℂ, ∃ v : F →+* ℝ, w = Complex.ofRealHom.comp v)
    (x : WrittenLattice n δ) (U : LatData F (Fin δ)) (hx : IsEncodingOf θ x U.lat)
    (v₀ : Place F) (hδ : 0 < δ) (e : Fin r ≃ SST ν)
    (f : (a : Path ν ν) → Fin (s a) ≃ SST a.shape)
    (X : WrittenCovariance (n := n) (r := r)) (Y : Matrix (SST ν) (SST ν) F)
    (written : X.map θ.equivFun.symm = Y.submatrix e e)
    (G : WrittenSquareMajorants n s) (ρ : Path ν ν → ℚ) (a : Path ν ν)
    (χ : WrittenSquareFunctionals n s) (major : MForm F (SST a.shape)) (bound : s a*n ≤ D)
    (good : (U.weylN a.shape).IsMajorized major)
    (a₀ : (G a).1.map θ.equivFun.symm = major.φ.submatrix (f a) (f a))
    (aG : (G a).2.map θ.equivFun.symm = major.G.submatrix (f a) (f a))
    (hρ : latticeRoundingTheta p (finrank ℚ F) (mRoot δ ν.cols) * Real.sqrt major.s * epsRoot a ≤ ρ a)
    (answers : AllowedAnswers SamplingAndCoins) :
    let C := rootFiltered (ν := ν) U (varpi Path.R F)
    let trial := writtenSquareTrial p (writeCells A) x e f X G ρ a χ
    let center := (2⁻¹ : F) • C.center Finset.univ Y (fun b i => θ.equivFun.symm (χ b ((f b).symm i))) a
    trial.Asks answers (OnInstance D) ∧
      trial.Sure answers (fun o => ∀ u ∈ o, (C.L a).Rounded (C.hatLift a)
        (fromBlocks (U.weylN ν).T 0 0 (U.weylN ν).T) (ρ a) center
        (fun i => θ.equivFun.symm (u ((f a).symm i)))) ∧
      trial.prob gauss (· = none) ≤ 1/2 := by
  let C := rootFiltered (ν := ν) U (varpi Path.R F)
  let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
  let E := writtenSharpLatticeBasis (writtenSharpLatticeRows T (of (periodSharpRows p n (writeCells A)))
    (writtenWeylLattice T x a.shape (f a)))
  let H := writtenWeylMetric T x.2 ν e
  let L := rationalSquareRoundingLift a e (f a)
  let c := writtenFilteredCenter Finset.univ X (fun b => rationalSquareRoundingTheta b e (f b))
    (fun b => rationalSquareRoundingComp b e (f b)) χ a
  let S := reindexNLat (C.L a) (f a)
  let q := roundingBlockCoordinates e
  let M := fromBlocks (U.weylN ν).T 0 0 (U.weylN ν).T
  let : S.toHermitianLattice.Full := S.full
  have he : IsZBasis (sharpMod S.carrierModule) (fun k i => θ.equivFun.symm (E k i)) :=
    writtenWeylSharpBasis_decode hz pres size x U hx hδ a.shape (f a)
  have metric : H.map θ.equivFun.symm = (U.weylN ν).T.submatrix e e := by
    have h := writtenWeylMetric_eq hz pres size x.2 ν e
    dsimp only at h
    rw [writtenLatDataMetric_eq x U hx v₀] at h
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
  have ok := writtenLatticeRoundingAlg_spec hz pres size realField (Nat.mul_pos hs hn)
    (reindexNLat_isMajorized (C.L a) (f a) major good) E he (G a).1 (G a).2 a₀ aG
    c L (writtenRoundingCap (ρ a) H) (rationalSquareRoundingLift_eq a e (f a) U)
    data (writtenRoundingCap_eq θ e (ρ a) metric) hρ answers
  have decodeCenter : (fun k => θ.equivFun.symm (c k)) ∘ (f a).symm =
      (2⁻¹ : F) • C.center Finset.univ Y (fun b i => θ.equivFun.symm (χ b ((f b).symm i))) a := by
    funext k
    have eq := writtenSquareCenter_eq U θ e f X Y written χ a ((f a).symm k)
    dsimp only at eq
    rw [(f a).apply_symm_apply] at eq
    exact eq
  dsimp only [writtenSquareTrial]
  rw [readPeriodCells_write]
  refine ⟨ok.1.mono (OnInstance.mono bound), ?_, ok.2.1⟩
  intro o out u mem
  have pass := ok.2.2 o out u (by simpa using mem)
  have goal := reindexNLat_rounded (C.L a) (C.hatLift a) M (f a) q pass
  rw [decodeCenter] at goal
  exact goal

end PrimeFiltration.OneField
