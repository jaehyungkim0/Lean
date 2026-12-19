import SubexponentialFiltration.BinaryNormalize
import SubexponentialFiltration.BinaryDescent
import SubexponentialFiltration.FinalPlaneScale
import PrimeFiltration.PeriodTowerTerminalForm

namespace SubexponentialFiltration

open QL QL.P01 QL.Shape QL.Square Matrix Module NumberField PrimeFiltration OneField
open scoped MatrixOrder ENNReal

/-- The last symmetric power is degree one. In that degree the Weyl
coefficient order is converted to the supplied plane basis before the
integer rescaling. -/
noncomputable def binaryTerminalForm {n : ℕ} {ν : Shape 2} (hν : ν = ω 2 1)
    (raw : NormalizedRow n ν) : WrittenCovariance (n := n) (r := 2) :=
  finalPlaneForm 2 raw.2.2 (periodTowerTerminalForm (by decide) (hν ▸ raw))

theorem binaryTerminalForm_spec {n : ℕ} {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    (θ : Basis (Fin n) ℚ F) (U : LatData F (Fin 2)) {ν : Shape 2} (hν : ν = ω 2 1)
    (raw : NormalizedRow n ν)
    (good : (U.weylN ν).IsMajorized (decodeWeylMajorant θ ⟨ν,raw⟩).2)
    (lo : let A := (decodeWeylMajorant θ ⟨ν,raw⟩).2
      TotLe (((3/10*A.s : ℚ) : F) • (U.weylN ν).T) ((dimV ν : F) • A.φ))
    (hi : let A := (decodeWeylMajorant θ ⟨ν,raw⟩).2
      TotLe ((dimV ν : F) • A.φ) ((A.s : F) • (U.weylN ν).T)) :
    let H := (binaryTerminalForm hν raw).map θ.equivFun.symm
    U.lat.IsIntegralForm H ∧ TotLe (((1/3 : ℚ) : F) • U.T) H ∧
      TotLe H (((raw.2.2/2+10/9 : ℚ) : F) • U.T) := by
  subst ν
  let e := (SST.oneEquiv (by decide : 0 < (2 : ℕ))).symm
  let G := periodTowerTerminalForm (by decide) raw
  let A := (decodeWeylMajorant θ ⟨ω 2 1,raw⟩).2
  have deg : dimV (ω 2 1) = 2 := by
    rw [dimV_eq_card,Fintype.card_congr (SST.oneEquiv (by decide : 0 < (2 : ℕ))),Fintype.card_fin]
  have metric : (U.weylN (ω 2 1)).T.submatrix e e = U.T := by
    change (ssForm (ω 2 1) U.T).submatrix e e = U.T
    rw [ssForm_ω_one (by decide : 0 < (2 : ℕ)),Matrix.submatrix_submatrix]
    simp [e]
  have sub {B D : Matrix (SST (ω 2 1)) (SST (ω 2 1)) F} (le : TotLe B D) :
      TotLe (B.submatrix e e) (D.submatrix e e) := fun v => by
    simpa only [← submatrix_map] using submatrix_mono (le v) e
  change TotLe (((3/10*A.s : ℚ) : F) • (U.weylN (ω 2 1)).T) ((dimV (ω 2 1) : F) • A.φ) at lo
  change TotLe ((dimV (ω 2 1) : F) • A.φ) ((A.s : F) • (U.weylN (ω 2 1)).T) at hi
  rw [deg] at lo hi
  have Gl : TotLe (((3/10*raw.2.2 : ℚ) : F) • U.T) ((2 : F) • G.map θ.equivFun.symm) := by
    have h := sub lo
    change TotLe (((3/10*raw.2.2 : ℚ) : F) • (U.weylN (ω 2 1)).T.submatrix e e)
      ((2 : F) • G.map θ.equivFun.symm) at h
    rwa [metric] at h
  have Gh : TotLe ((2 : F) • G.map θ.equivFun.symm) ((raw.2.2 : F) • U.T) := by
    have h := sub hi
    change TotLe ((2 : F) • G.map θ.equivFun.symm)
      ((raw.2.2 : F) • (U.weylN (ω 2 1)).T.submatrix e e) at h
    rwa [metric] at h
  have integral : U.lat.IsIntegralForm (G.map θ.equivFun.symm) :=
    U.isIntegralForm_of_weyl_one (by decide) good.integral
  exact finalPlaneForm_spec θ U.lat U.pos G (by decide) good.s_pos integral.2 Gl Gh

/-- Return the final form in the supplied basis, keeping explicit
failure and retaining the unnormalized degree-one comparison. -/
noncomputable def binaryEnding [Part3.Apps] [Pow2Rule] {n : ℕ} (m : ℕ)
    (T : Fin n → Fin n → Fin n → ℚ) (one : Fin n → ℚ) (x : WrittenLattice n 2)
    (row : BinaryRowMajorants n) (det : BinaryDetMajorants n) :
    Alg SamplingAndCoins (Option (WrittenCovariance (n := n) (r := 2))) :=
  (binaryDescent m 1 T one x row det).bind fun out =>
    Alg.step [] (out.map (binaryTerminalForm (one_smul ℕ _)))

set_option maxHeartbeats 1400000 in
theorem binaryEnding_spec [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]
    {m n D : ℕ} [NeZero m] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {m} ℚ K] {ζ : K} {F : IntermediateField ℚ K} [IsTotallyReal F]
    {θ : Basis (Fin n) ℚ F} {T : Fin n → Fin n → Fin n → ℚ} (root : IsPrimitiveRoot ζ m)
    (B : Basis (Fin n) ℤ (𝓞 F)) (hB : ∀ i, (B i : F) = θ i)
    (hT : IsMultiplicationTable θ T) (one : Fin n → ℚ) (hOne : θ.equivFun.symm one = 1)
    (x : WrittenLattice n 2) (U : LatData F (Fin 2)) (enc : IsEncodingOf θ x U.lat)
    (v₀ : Place F) (row : BinaryRowMajorants n) (det : BinaryDetMajorants n)
    (bound : ∀ a : Path (1 • ω 2 1) (1 • ω 2 1), writtenShapeRank a.shape*n ≤ D)
    (rowGood : ∀ a ≤ 1, (U.weylN ((2*(1-a)) • ω 2 1)).IsMajorized
      (decodeWeylMajorant θ ⟨_,row (2*(1-a))⟩).2)
    (detGood : ∀ a ≤ 1, (U.weylN (a • ω 2 2)).IsMajorized
      (decodeWeylMajorant θ ⟨_,det a⟩).2)
    {Q : ℝ} {cap : ℚ} (capPos : 0 < cap)
    (estimate : ∀ a ≤ 1, (decodeWeylMajorant θ ⟨_,row (2*(1-a))⟩).2.logBound +
      (decodeWeylMajorant θ ⟨_,det a⟩).2.logBound ≤ Q)
    (budget : Q/2 + Real.log (periodSquareLoss (n*m) n (1 • ω 2 1)) ≤ Real.log (cap : ℝ))
    (answers : AllowedAnswers SamplingAndCoins) :
    let run := binaryEnding m T one x row det
    run.Sure answers (fun out => ∀ a ∈ out, let H := a.map θ.equivFun.symm
      U.lat.IsIntegralForm H ∧ TotLe (((1/3 : ℚ) : F) • U.T) H ∧
        TotLe H (((cap/2+10/9 : ℚ) : F) • U.T)) ∧
    run.prob gauss (· = none) ≤ 1/4 := by
  intro run
  have spec := binaryDescent_spec root B hB hT one hOne x U enc v₀ (by decide : 0 < 1)
    row det bound rowGood detGood estimate answers
  constructor
  · unfold run binaryEnding
    refine Alg.Sure.bind
      (R := fun out : Option (WrittenCovariance (n := n) (r := 2)) => ∀ a ∈ out,
        let H := a.map θ.equivFun.symm
        U.lat.IsIntegralForm H ∧ TotLe (((1/3 : ℚ) : F) • U.T) H ∧
          TotLe H (((cap/2+10/9 : ℚ) : F) • U.T)) spec.1.sure ?_
    intro a ok
    apply Alg.Sure.step
    cases a with
    | none => simp
    | some raw =>
      intro b mem
      have eq : binaryTerminalForm (one_smul ℕ _) raw = b := by simpa using mem
      subst b
      obtain ⟨good,scale,lo,hi⟩ := ok raw rfl
      obtain ⟨int,low,high⟩ := binaryTerminalForm_spec θ U (one_smul ℕ _) raw good lo hi
      have rawCap : raw.2.2 ≤ cap := by
        apply (Rat.cast_le (K := ℝ)).mp
        exact (Real.log_le_log_iff (Rat.cast_pos.mpr good.s_pos) (Rat.cast_pos.mpr capPos)).mp
          (scale.trans budget)
      exact ⟨int,low,high.trans (U.pos.smul_mono (by linarith))⟩
  · unfold run binaryEnding
    rw [Alg.prob_bind_step]
    simpa only [Option.map_eq_none_iff] using spec.2

end SubexponentialFiltration
