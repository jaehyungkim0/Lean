import PrimeFiltration.SmoothTotientRoundingTrial
import PrimeFiltration.PrimePowerWeylSharpBasis
import PrimeFiltration.TableWrittenWeyl
import PrimeFiltration.PeriodTableauRoundingLoop

namespace PrimeFiltration

open QL QL.P01 QL.Square QL.Shape QL.Descent Matrix Module NumberField OneField
open scoped ENNReal

variable {n δ g j r : ℕ} {hg : g ∈ Set.Ioo 0 δ} {s : AlphaEven hg (2*j) → ℕ}

/-- Execute one attempt at the intrinsic shape, with the sharp basis and
center computed from the written source and the earlier functionals. -/
noncomputable def smoothTableauRoundingTrial (p : ℕ) (T : Fin n → Fin n → Fin n → ℚ) (one : Fin n → ℚ)
    (x : WrittenLattice n δ) (e : Fin r ≃ SST ((2*j) • ω δ g))
    (f : (a : AlphaEven hg (2*j)) → Fin (s a) ≃ SST a.1.nu)
    (B : Finset (AlphaEven hg (2*j))) (X : Matrix (Fin r) (Fin r) (Fin n → ℚ))
    (G : WrittenTableauMajorants n s) (ρ : AlphaEven hg (2*j) → ℚ)
    (a : AlphaEven hg (2*j)) (χ : WrittenTableauFunctionals n s) :
    Alg SamplingAndCoins (Option (Fin (s a) → Fin n → ℚ)) :=
  let D := primePowerSharpRows T
  let E := writtenSharpLatticeBasis
    (writtenSharpLatticeRows T D (tableWrittenWeylLattice T one x a.1.nu (f a)))
  let H := tableWrittenWeylMetric T one x.2 ((2*j) • ω δ g) e
  let L := rationalTableauRoundingLift a e (f a)
  let c := writtenFilteredCenter B X (fun b => rationalTableauRoundingTheta b e (f b))
    (fun b => rationalTableauRoundingComp b e (f b)) χ a
  smoothLatticeRoundingAlg p T E (G a).1 (G a).2 c L (writtenRoundingCap (ρ a) H)

/-- Round all the requested intrinsic shapes in order, using the actual
written centers and exact acceptance tests. -/
noncomputable def smoothTableauRoundingLoop
    (p : ℕ) (T : Fin n → Fin n → Fin n → ℚ) (one : Fin n → ℚ) (x : WrittenLattice n δ)
    (e : Fin r ≃ SST ((2*j) • ω δ g))
    (f : (a : AlphaEven hg (2*j)) → Fin (s a) ≃ SST a.1.nu)
    (B : Finset (AlphaEven hg (2*j))) (X : Matrix (Fin r) (Fin r) (Fin n → ℚ))
    (G : WrittenTableauMajorants n s) (ρ : AlphaEven hg (2*j) → ℚ) :
    Alg SamplingAndCoins (Option (WrittenTableauFunctionals n s)) :=
  filteredRoundingLoop (smoothTableauRoundingTrial p T one x e f B X G ρ) B.sort (fun _ _ _ => 0)

variable {p D : ℕ} [NeZero p] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ F}
    {T : Fin n → Fin n → Fin n → ℚ}
    [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound] [IsTotallyReal F]

set_option maxHeartbeats 2100000 in
/-- The actual written tableau trial computes the proper center, asks on
the intrinsic shape, and certifies its rounding under the supplied majorant. -/
theorem smoothTableauRoundingTrial_spec (hz : IsPrimitiveRoot ζ p)
    (B₀ : Basis (Fin n) ℤ (𝓞 F)) (hB₀ : ∀ i, (B₀ i : F) = θ i)
    (hT : IsMultiplicationTable θ T) (one : Fin n → ℚ) (hOne : θ.equivFun.symm one = 1)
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
    (hρ : latticeRoundingTheta (n*p) (finrank ℚ F) (calculus U hg j).nZ *
      Real.sqrt major.s * (calculus U hg j).fil.ε a ≤ ρ a)
    (answers : AllowedAnswers SamplingAndCoins) :
    let C := calculus U hg j
    let trial := smoothTableauRoundingTrial p T one x e f B X G ρ a χ
    let center := (2⁻¹ : F) • C.fil.center B Y (fun b i => θ.equivFun.symm (χ b ((f b).symm i))) a
    trial.Asks answers (OnInstance D) ∧
      trial.Sure answers (fun o => ∀ u ∈ o, (C.fil.L a).Rounded (C.fil.hatLift a)
        (fromBlocks C.L.T 0 0 C.L.T) (ρ a) center (fun i => θ.equivFun.symm (u ((f a).symm i)))) ∧
      trial.prob gauss (· = none) ≤ 1/2 := by
  let C := calculus U hg j
  let valid := valid_calculus U hg j hj
  let E := writtenSharpLatticeBasis (writtenSharpLatticeRows T (primePowerSharpRows T)
    (tableWrittenWeylLattice T one x a.1.nu (f a)))
  let H := tableWrittenWeylMetric T one x.2 ((2*j) • ω δ g) e
  let L := rationalTableauRoundingLift a e (f a)
  let c := writtenFilteredCenter B X (fun b => rationalTableauRoundingTheta b e (f b))
    (fun b => rationalTableauRoundingComp b e (f b)) χ a
  let S := reindexNLat (C.fil.L a) (f a)
  let a' := reindexMForm major (f a)
  let q := roundingBlockCoordinates e
  let M := fromBlocks C.L.T 0 0 C.L.T
  let : S.toHermitianLattice.Full := S.full
  have he : IsZBasis (sharpMod S.carrierModule) (fun k i => θ.equivFun.symm (E k i)) :=
    primePowerWeylSharpBasis_decode hT B₀ hB₀ x U hx a.1.nu (f a)
  have metric : H.map θ.equivFun.symm = C.L.T.submatrix e e := by
    have h := tableWrittenWeylMetric_eq hT one hOne x.2 ((2*j) • ω δ g) e
    rw [primePowerLatDataMetric_eq x U hx v₀] at h
    exact h
  have hn : 0 < n := by
    rw [← Fintype.card_fin n, ← Module.finrank_eq_card_basis θ]
    exact finrank_pos
  have hs : 0 < s a := ((f a).symm (ssTop _)).pos
  have rd := valid.filtered.roundingData C.L.over a
    (m := (C.nZ : ℝ)) (by exact_mod_cast valid.one_le_nZ)
    (fun v => by exact_mod_cast valid.card_Z a v)
  have data := reindexNLat_roundingData (C.fil.L a) (C.fil.hatLift a) M (f a) q rd
  have nf : finrank ℚ F = n := by simpa using finrank_eq_card_basis θ
  have ok := smoothLatticeRoundingAlg_spec hz hT (Nat.mul_pos hs hn)
    (reindexNLat_isMajorized (C.fil.L a) (f a) major good) E he (G a).1 (G a).2 a₀ aG
    c L (writtenRoundingCap (ρ a) H) (rationalTableauRoundingLift_eq a e (f a) U)
    data (writtenRoundingCap_eq θ e (ρ a) metric) (by simpa only [nf, show (reindexMForm major (f a)).s = major.s from rfl] using hρ) answers
  have decodeCenter : (fun k => θ.equivFun.symm (c k)) ∘ (f a).symm =
      (2⁻¹ : F) • C.fil.center B Y (fun b i => θ.equivFun.symm (χ b ((f b).symm i))) a := by
    funext k
    have eq := writtenTableauRoundingCenter_eq U θ e f B X Y written χ a ((f a).symm k)
    dsimp only at eq
    rw [(f a).apply_symm_apply] at eq
    exact eq
  dsimp only [smoothTableauRoundingTrial]
  refine ⟨ok.1.mono (OnInstance.mono bound), ?_, ok.2.1⟩
  intro o out u mem
  have pass := ok.2.2 o out u (by simpa using mem)
  have goal := reindexNLat_rounded (C.fil.L a) (C.fil.hatLift a) M (f a) q pass
  rw [decodeCenter] at goal
  exact goal

set_option maxHeartbeats 1300000 in
/-- The written loop returns the intrinsic filtration certificate, with
bounded rejection and validity of every sampling query. -/
theorem smoothTableauRoundingLoop_spec (hz : IsPrimitiveRoot ζ p)
    (B₀ : Basis (Fin n) ℤ (𝓞 F)) (hB₀ : ∀ i, (B₀ i : F) = θ i)
    (hT : IsMultiplicationTable θ T) (one : Fin n → ℚ) (hOne : θ.equivFun.symm one = 1)
    (x : WrittenLattice n δ) (U : LatData F (Fin δ)) (hx : IsEncodingOf θ x U.lat)
    (v₀ : Place F) (hj : 2 ≤ j) (e : Fin r ≃ SST ((2*j) • ω δ g))
    (f : (a : AlphaEven hg (2*j)) → Fin (s a) ≃ SST a.1.nu)
    (B : Finset (AlphaEven hg (2*j))) (X : Matrix (Fin r) (Fin r) (Fin n → ℚ))
    (Y : Matrix (SST ((2*j) • ω δ g)) (SST ((2*j) • ω δ g)) F)
    (written : X.map θ.equivFun.symm = Y.submatrix e e)
    (G : WrittenTableauMajorants n s) (ρ : AlphaEven hg (2*j) → ℚ)
    (major : (a : AlphaEven hg (2*j)) → MForm F (SST a.1.nu))
    (bound : ∀ a ∈ B, (s a)*n ≤ D)
    (good : ∀ a ∈ B, ((calculus U hg j).fil.L a).IsMajorized (major a))
    (a₀ : ∀ a ∈ B, (G a).1.map θ.equivFun.symm = (major a).φ.submatrix (f a) (f a))
    (aG : ∀ a ∈ B, (G a).2.map θ.equivFun.symm = (major a).G.submatrix (f a) (f a))
    (hρ : ∀ a ∈ B, latticeRoundingTheta (n*p) (finrank ℚ F) (calculus U hg j).nZ *
      Real.sqrt (major a).s * (calculus U hg j).fil.ε a ≤ ρ a)
    (answers : AllowedAnswers SamplingAndCoins) :
    let C := calculus U hg j
    let alg := smoothTableauRoundingLoop p T one x e f B X G ρ
    alg.Abides answers (OnInstance D) (fun opt => ∀ χ ∈ opt,
      C.fil.Passed C.L.T B ρ Y (fun a i => θ.equivFun.symm (χ a ((f a).symm i)))) ∧
    alg.prob gauss (· = none) ≤ 1/4 := by
  let C := calculus U hg j
  let trial := smoothTableauRoundingTrial p T one x e f B X G ρ
  let decode (a : AlphaEven hg (2*j)) (u : Fin (s a) → Fin n → ℚ) (i : SST a.1.nu) :=
    θ.equivFun.symm (u ((f a).symm i))
  have localSpec (a : AlphaEven hg (2*j)) (ha : a ∈ B) (χ : WrittenTableauFunctionals n s)
      (ans : AllowedAnswers SamplingAndCoins) :
      (trial a χ).Asks ans (OnInstance D) ∧ (trial a χ).Sure ans (fun o => ∀ u ∈ o,
        (C.fil.L a).Rounded (C.fil.hatLift a) (fromBlocks C.L.T 0 0 C.L.T) (ρ a)
          ((2⁻¹ : F) • C.fil.center B Y (fun b => decode b (χ b)) a) (decode a u))
      ∧ (trial a χ).prob gauss (· = none) ≤ 1/2 :=
    smoothTableauRoundingTrial_spec hz B₀ hB₀ hT one hOne x U hx v₀ hj e f B X Y written
      G ρ a χ (major a) (bound a ha) (good a ha) (a₀ a ha) (aG a ha) (hρ a ha) ans
  have checked := filteredRoundingLoop_spec C.fil C.L.T Y ρ B B.sort
    (fun _ => Finset.mem_sort (· ≤ ·)) B.sortedLT_sort.pairwise decode
    (fun _ _ _ => 0) trial answers D localSpec
  exact checked

end PrimeFiltration
