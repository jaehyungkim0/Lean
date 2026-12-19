import PrimeFiltration.TableShapeModel
import PrimeFiltration.PrimePowerSchedulerBudget
import PrimeFiltration.SmoothTotientDeterminantDescent
import PrimeFiltration.PeriodSchedulerDeterminant

namespace PrimeFiltration

open QL QL.P01 QL.Shape QL.Approx QL.Boot Matrix Module NumberField OneField RankOne
open scoped MatrixOrder ENNReal

section
/-- The field coordinates of the integral form, its majorizing metric,
and the rational scale used by the approximation interface. -/
noncomputable def tablePowerMajorizedTriple {n : ℕ} (T : Fin n → Fin n → Fin n → ℚ) (one : Fin n → ℚ)
    (h : Fin n → ℚ) (k : ℕ) (ans : (Fin n → ℚ) × ℚ) :
    (Fin n → ℚ) × (Fin n → ℚ) × ℚ :=
  (ans.1, ans.2 • tablePowCoeff T one h k, ans.2)

theorem tablePowerMajorizedTriple_poly {Γ : Ctx} {n k : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ} {one : ∀ i, Fin (n i) → ℚ} {h : ∀ i, Fin (n i) → ℚ}
    {ans : ∀ i, (Fin (n i) → ℚ) × ℚ}
    (hn : PolyU Γ n) (hk : PolyU Γ k) (hT : Poly Γ T) (ho : Poly Γ one) (hh : Poly Γ h) (ha : Poly Γ ans) :
    Poly Γ fun i => tablePowerMajorizedTriple (T i) (one i) (h i) (k i) (ans i) := by
  let en := PolyEnum.fin hn
  have pow := tablePowCoeff_poly hk hT ho hh
  have second : Poly Γ fun i => (ans i).2 • tablePowCoeff (T i) (one i) (h i) (k i) := by
    apply Poly.lam en
    simp only [Pi.smul_apply, smul_eq_mul]
    exact ha.snd.weaken.rat_mul (pow.weaken.app Poly.var)
  exact ha.fst.mk (second.mk ha.snd)

variable {n : ℕ} {L : Type} [Field L] [NumberField L]
    {F : IntermediateField ℚ L} [IsTotallyReal F]
    {θ : Basis (Fin n) ℚ F} {T : Fin n → Fin n → Fin n → ℚ}

/-- The same written integral form and scale inhabit the approximation
library's majorization predicate on the intrinsic line. -/
theorem tablePowerMajorized_isMajorized (hT : IsMultiplicationTable θ T) (one : Fin n → ℚ)
    (hOne : θ.equivFun.symm one = 1)
    (I : FractionalIdealOf F) (h : Fin n → ℚ) (pos : ∀ v : Place F, 0 < v (θ.equivFun.symm h)) (k : ℕ)
    (S : NLat F (Fin 1)) (same : S.toHermitianLattice = powerLine I (θ.equivFun.symm h) pos k)
    (ans : (Fin n → ℚ) × ℚ) (quality : PeriodPowerMajorized θ I (θ.equivFun.symm h) pos k ans) :
    let a := tablePowerMajorizedTriple T one h k ans
    S.IsMajorized ⟨formMatrix (θ.equivFun.symm a.1), formMatrix (θ.equivFun.symm a.2.1), a.2.2⟩ := by
  let H := θ.equivFun.symm h
  let φ := formMatrix (θ.equivFun.symm ans.1)
  have integral : S.toHermitianLattice.IsIntegralForm φ := same ▸ quality.1
  have metric : S.T = formMatrix (H^k) := by
    obtain ⟨v⟩ : Nonempty (Place F) := inferInstance
    have e : S.toHermitianLattice.metric.gram v = (formMatrix (H^k)).map v := by rw [same]; rfl
    rw [S.over v] at e
    apply Matrix.ext
    intro i j
    exact v.injective (congrFun₂ e i j)
  have comparison : formMatrix (θ.equivFun.symm (ans.2 • tablePowCoeff T one h k)) = ((ans.2 : F) • S.T) := by
    rw [metric, map_smul, decode_tablePowCoeff hT one hOne, Rat.smul_def]
    rfl
  change S.IsMajorized ⟨φ,formMatrix (θ.equivFun.symm (ans.2 • tablePowCoeff T one h k)),ans.2⟩
  rw [comparison]
  apply NLat.IsMajorized.ofForm (x := (ans.2 : ℝ)) integral _ (by simp) quality.2.1
  intro v
  rw [metric]
  change formMatrix (v (θ.equivFun.symm ans.1)) ≤ _
  rw [Matrix.le_iff]
  let M : Matrix (Fin 1) (Fin 1) ℝ :=
    (ans.2 : ℝ) • (formMatrix (H^k)).map v - formMatrix (v (θ.equivFun.symm ans.1))
  change M.PosSemidef
  rw [eq_diagonal_unique M, Matrix.posSemidef_diagonal_iff]
  intro j
  change 0 ≤ (ans.2 : ℝ) * v (H^k) - v (θ.equivFun.symm ans.1)
  rw [map_pow]
  exact sub_nonneg.2 (quality.2.2 v)

end

/-- Write the scalar determinant form and its comparison in tableau coordinates. -/
noncomputable def tableSchedulerDeterminantEntry {n δ : ℕ} (T : Fin n → Fin n → Fin n → ℚ) (one : Fin n → ℚ)
    (x : WrittenLattice n δ) (k : ℕ) (a : (Fin n → ℚ) × ℚ) :
    WrittenNormalizedMajorant n (writtenShapeRank (k • ω δ δ)) :=
  let b := tablePowerMajorizedTriple T one ((writtenDeterminantUniform T x).2 0 0) k a
  (fun _ _ => b.1, fun _ _ => b.2.1, b.2.2)

variable {p N n δ : ℕ} [NeZero p] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin (n+1)) ℚ F}
    {T : Fin (n+1) → Fin (n+1) → Fin (n+1) → ℚ} [IsTotallyReal F]

set_option maxHeartbeats 1850000 in
theorem tableSchedulerDeterminantEntry_spec [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]
    {η : ℝ} {Θ : ℚ} (P : Setting Const.boot (primePowerCalibration N p (n+1)) δ η)
    (calibration : P.cQ = 22 * Real.log Θ)
    (root : IsPrimitiveRoot ζ p)
    (B₀ : Basis (Fin (n+1)) ℤ (𝓞 F)) (hB₀ : ∀ i, (B₀ i : F) = θ i)
    (short : ∀ (v : Place F) j, |v (θ j)| ≤ (p : ℝ)) (degree : n+1 ≤ p)
    (hT : IsMultiplicationTable θ T) (one : Fin (n+1) → ℚ) (hOne : θ.equivFun.symm one = 1)
    (U : LatData F (Fin δ)) (x : WrittenLattice (n+1) δ) (hx : IsEncodingOf θ x U.lat) (v₀ : Place F)
    (k : ℕ) (answers : AllowedAnswers SamplingAndCoins) :
    let X := tableComputedShapeModel P calibration (m₁ := (n+1)*p) (by
      intro v
      exact (Finset.sum_le_sum (fun j _ => short v j)).trans_eq (by simp)) B₀ hB₀ hT one hOne U x hx v₀
    let run := smoothDeterminantDescent p T one x k
    run.Abides answers (OnInstance (n+1)) (fun out => ∀ a ∈ out,
      let e := tableSchedulerDeterminantEntry T one x k a
      X.Maj (ν := k • ω δ δ) e ∧
        X.lb (ν := k • ω δ δ) e ≤ 2 * k * U.lat.degree.deg ⊤ + cphi (primePowerCalibration N p (n+1))) ∧
      run.prob gauss (· = none) ≤ 1/2 := by
  intro X run
  let ν := k • ω δ δ
  let e := (uniformDeterminantCoordinate δ k).symm
  let S := reindexNLat (U.weylN ν) e
  have hd := two_pos.trans_le P.two_le_δ
  obtain ⟨spec, failure⟩ := smoothDeterminantDescent_spec root B₀ hB₀ hT one hOne v₀ x U hx hd k answers
  refine ⟨⟨?_,spec.asks⟩,failure⟩
  intro out hOut a ha
  obtain ⟨pos, line, major, log⟩ := spec.sure out hOut a ha
  let b := tableSchedulerDeterminantEntry T one x k a
  let dec := (decodeWeylMajorant θ ⟨ν,b⟩).2
  let h := (writtenDeterminantUniform T x).2 0 0
  let q := tablePowerMajorizedTriple T one h k a
  have entry : (reindexMForm dec e) =
      (⟨formMatrix (θ.equivFun.symm q.1), formMatrix (θ.equivFun.symm q.2.1), q.2.2⟩ : MForm F (Fin 1)) := by
    rfl
  have sat : S.toHermitianLattice = powerLine (∏ j, U.ideal j) (θ.equivFun.symm h) pos k := line
  have quality := tablePowerMajorized_isMajorized hT one hOne (∏ j, U.ideal j) h pos k S sat a major
  refine ⟨reindexNLat_isMajorized_reflect (U.weylN ν) e dec (entry.symm ▸ quality), ?_⟩
  change Real.log (a.2 : ℝ) ≤ 2 * k * U.lat.deg + cphi (primePowerCalibration N p (n+1))
  have pp := NeZero.pos p
  have bound : (n+1)*p ≤ p^3 := by
    exact (Nat.mul_le_mul_right p degree).trans (by
      rw [← pow_two]
      exact Nat.pow_le_pow_right pp (by decide))
  have loss := primePowerDeterminantLoss_calibration (b := N) (Nat.mul_pos (Nat.succ_pos n) pp)
    (Nat.succ_pos n) bound
  linarith only [log, loss]

end PrimeFiltration
