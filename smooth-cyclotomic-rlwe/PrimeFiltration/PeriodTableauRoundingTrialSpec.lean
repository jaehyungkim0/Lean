import PrimeFiltration.PeriodTableauRoundingTrial

namespace PrimeFiltration.OneField
open QL QL.P01 QL.Square QL.Shape QL.Descent Matrix Module NumberField
open scoped ENNReal

variable {p n δ g j r D : ℕ} {hg : g ∈ Set.Ioo 0 δ} {s : AlphaEven hg (2*j) → ℕ}
    [Fact p.Prime] {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
    {ζ : K} {F : IntermediateField ℚ K} {θ : Basis (Fin n) ℚ F} {A : Fin n → Finset (ZMod p)}
    [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound] [IsTotallyReal F]

set_option maxHeartbeats 2100000 in
/-- The actual written tableau trial computes the proper center, asks on
the intrinsic shape, and certifies its rounding under the supplied majorant. -/
theorem writtenTableauRoundingTrial_spec (hz : IsPrimitiveRoot ζ p)
    (pres : IsPeriodPresentation ζ F θ A) (size : ∀ i, (A i).card = finrank F K)
    (realField : ∀ w : F →+* ℂ, ∃ v : F →+* ℝ, w = Complex.ofRealHom.comp v)
    (x : WrittenLattice n δ) (U : LatData F (Fin δ)) (hx : IsEncodingOf θ x U.lat)
    (v₀ : Place F) (hj : 2 ≤ j) (e : Fin r ≃ SST ((2*j) • ω δ g))
    (f : (a : AlphaEven hg (2*j)) → Fin (s a) ≃ SST a.1.nu)
    (B : Finset (AlphaEven hg (2*j))) (X : Matrix (Fin r) (Fin r) (Fin n → ℚ))
    (Y : Matrix (SST ((2*j) • ω δ g)) (SST ((2*j) • ω δ g)) F)
    (written : X.map θ.equivFun.symm = Y.submatrix e e)
    (G : WrittenTableauMajorants n s) (ρ : AlphaEven hg (2*j) → ℚ)
    (a : AlphaEven hg (2*j)) (χ : WrittenTableauFunctionals n s)
    (major : MForm F (SST a.1.nu)) (bound : (s a)*n ≤ D)
    (good : ((calculus U hg j).fil.L a).IsMajorized major)
    (a₀ : (G a).1.map θ.equivFun.symm = major.φ.submatrix (f a) (f a))
    (aG : (G a).2.map θ.equivFun.symm = major.G.submatrix (f a) (f a))
    (hρ : latticeRoundingTheta p (finrank ℚ F) (calculus U hg j).nZ *
      Real.sqrt major.s * (calculus U hg j).fil.ε a ≤ ρ a)
    (answers : AllowedAnswers SamplingAndCoins) :
    let C := calculus U hg j
    let trial := writtenTableauRoundingTrial p (writeCells A) x e f B X G ρ a χ
    let center := (2⁻¹ : F) • C.fil.center B Y (fun b i => θ.equivFun.symm (χ b ((f b).symm i))) a
    trial.Asks answers (OnInstance D) ∧
      trial.Sure answers (fun o => ∀ u ∈ o, (C.fil.L a).Rounded (C.fil.hatLift a)
        (fromBlocks C.L.T 0 0 C.L.T) (ρ a) center (fun i => θ.equivFun.symm (u ((f a).symm i)))) ∧
      trial.prob gauss (· = none) ≤ 1/2 := by
  let C := calculus U hg j
  let valid := valid_calculus U hg j hj
  let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
  let E := writtenSharpLatticeBasis (writtenSharpLatticeRows T (of (periodSharpRows p n (writeCells A)))
    (writtenWeylLattice T x a.1.nu (f a)))
  let H := writtenWeylMetric T x.2 ((2*j) • ω δ g) e
  let L := rationalTableauRoundingLift a e (f a)
  let c := writtenFilteredCenter B X (fun b => rationalTableauRoundingTheta b e (f b))
    (fun b => rationalTableauRoundingComp b e (f b)) χ a
  let S := reindexNLat (C.fil.L a) (f a)
  let a' := reindexMForm major (f a)
  let q := roundingBlockCoordinates e
  let M := fromBlocks C.L.T 0 0 C.L.T
  let : S.toHermitianLattice.Full := S.full
  have he : IsZBasis (sharpMod S.carrierModule) (fun k i => θ.equivFun.symm (E k i)) :=
    writtenWeylSharpBasis_decode hz pres size x U hx (hg.1.trans hg.2) a.1.nu (f a)
  have metric : H.map θ.equivFun.symm = C.L.T.submatrix e e := by
    have h := writtenWeylMetric_eq hz pres size x.2 ((2*j) • ω δ g) e
    dsimp only at h
    rw [writtenLatDataMetric_eq x U hx v₀] at h
    exact h
  have hn : 0 < n := by
    rw [← Fintype.card_fin n, ← Module.finrank_eq_card_basis θ]
    exact finrank_pos
  have hs : 0 < s a := ((f a).symm (ssTop _)).pos
  have rd := valid.filtered.roundingData C.L.over a
    (m := (C.nZ : ℝ)) (by exact_mod_cast valid.one_le_nZ)
    (fun v => by exact_mod_cast valid.card_Z a v)
  have data := reindexNLat_roundingData (C.fil.L a) (C.fil.hatLift a) M (f a) q rd
  have ok := writtenLatticeRoundingAlg_spec hz pres size realField (Nat.mul_pos hs hn)
    (reindexNLat_isMajorized (C.fil.L a) (f a) major good) E he (G a).1 (G a).2 a₀ aG
    c L (writtenRoundingCap (ρ a) H) (rationalTableauRoundingLift_eq a e (f a) U)
    data (writtenRoundingCap_eq θ e (ρ a) metric) hρ answers
  have decodeCenter : (fun k => θ.equivFun.symm (c k)) ∘ (f a).symm =
      (2⁻¹ : F) • C.fil.center B Y (fun b i => θ.equivFun.symm (χ b ((f b).symm i))) a := by
    funext k
    have eq := writtenTableauRoundingCenter_eq U θ e f B X Y written χ a ((f a).symm k)
    dsimp only at eq
    rw [(f a).apply_symm_apply] at eq
    exact eq
  dsimp only [writtenTableauRoundingTrial]
  rw [readPeriodCells_write]
  refine ⟨ok.1.mono (OnInstance.mono bound), ?_, ok.2.1⟩
  intro o out u mem
  have pass := ok.2.2 o out u (by simpa using mem)
  have goal := reindexNLat_rounded (C.fil.L a) (C.fil.hatLift a) M (f a) q pass
  rw [decodeCenter] at goal
  exact goal

end PrimeFiltration.OneField
