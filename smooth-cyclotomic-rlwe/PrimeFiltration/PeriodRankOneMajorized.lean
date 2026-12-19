import PrimeFiltration.PeriodDeterminantDescent
import QL.P01.Major.Basic

namespace PrimeFiltration.RankOne
open QL QL.P01 Module NumberField Matrix
open scoped MatrixOrder ENNReal

/-- The field coordinates of the integral form, its majorizing metric,
and the rational scale used by the approximation interface. -/
noncomputable def periodPowerMajorizedTriple {n : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (h : Fin n → ℚ) (k : ℕ) (ans : (Fin n → ℚ) × ℚ) :
    (Fin n → ℚ) × (Fin n → ℚ) × ℚ :=
  (ans.1, ans.2 • periodPowCoeff T h k, ans.2)

theorem periodPowerMajorizedTriple_poly {Γ : Ctx} {n k : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ} {h : ∀ i, Fin (n i) → ℚ}
    {ans : ∀ i, (Fin (n i) → ℚ) × ℚ}
    (hn : PolyU Γ n) (hk : PolyU Γ k) (hT : Poly Γ T) (hh : Poly Γ h) (ha : Poly Γ ans) :
    Poly Γ fun i => periodPowerMajorizedTriple (T i) (h i) (k i) (ans i) := by
  let en := PolyEnum.fin hn
  have pow := periodPowCoeff_poly en hk hT hh
  have second : Poly Γ fun i => (ans i).2 • periodPowCoeff (T i) (h i) (k i) := by
    apply Poly.lam en
    simp only [Pi.smul_apply, smul_eq_mul]
    exact ha.snd.weaken.rat_mul (pow.weaken.app Poly.var)
  exact ha.fst.mk (second.mk ha.snd)

variable {p n : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ F} {A : Fin n → Finset (ZMod p)} [IsTotallyReal F]

/-- The same written integral form and scale inhabit the approximation
library's majorization predicate on the intrinsic line. -/
theorem periodPowerMajorized_isMajorized (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ F θ A)
    (size : ∀ i, (A i).card = finrank F K)
    (I : FractionalIdealOf F) (h : Fin n → ℚ) (pos : ∀ v : Place F, 0 < v (θ.equivFun.symm h)) (k : ℕ)
    (S : NLat F (Fin 1)) (same : S.toHermitianLattice = powerLine I (θ.equivFun.symm h) pos k)
    (ans : (Fin n → ℚ) × ℚ) (quality : PeriodPowerMajorized θ I (θ.equivFun.symm h) pos k ans) :
    let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
    let a := periodPowerMajorizedTriple T h k ans
    S.IsMajorized ⟨formMatrix (θ.equivFun.symm a.1), formMatrix (θ.equivFun.symm a.2.1), a.2.2⟩ := by
  let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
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
  have comparison : formMatrix (θ.equivFun.symm (ans.2 • periodPowCoeff T h k)) = ((ans.2 : F) • S.T) := by
    rw [metric, map_smul, decode_periodPowCoeff hz pres size, Rat.smul_def]
    rfl
  change S.IsMajorized ⟨φ,formMatrix (θ.equivFun.symm (ans.2 • periodPowCoeff T h k)),ans.2⟩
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

/-- The accepted determinant answer supplies the approximation interface
on the actual rank-four determinant Weyl lattice. -/
theorem writtenDeterminantAnswer_isMajorized {m : ℕ}
    {θ' : Basis (Fin (m+1)) ℚ F} {A' : Fin (m+1) → Finset (ZMod p)}
    (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ F θ' A')
    (size : ∀ i, (A' i).card = finrank F K)
    (realField : ∀ w : F →+* ℂ, ∃ v : F →+* ℝ, w = Complex.ofRealHom.comp v)
    (v₀ : Place F) (x : WrittenLattice (m+1) 4) (U : LatData F (Fin 4))
    (hx : IsEncodingOf θ' x U.lat) (S : NLat F (Fin 1))
    (same : S.toHermitianLattice = (U.weyl (1 • Shape.ω 4 4)).lat.reindex (determinantCoordinate 1))
    (answers : AllowedAnswers SamplingAndCoins) (ans : (Fin (m+1) → ℚ) × ℚ) :
    let T := periodMultiplicationTable p (fun i => (A' i).image ZMod.val)
    let D : Matrix (Fin (m+1)) (Fin (m+1)) ℚ := .of (periodSharpRows p (m+1) (writeCells A'))
    let h := (periodWrittenDeterminant T x).2 0 0
    (writtenDeterminantDescent p T D x).Out answers (some ans) →
      let a := periodPowerMajorizedTriple T h 1 ans
      let form : MForm F (Fin 1) :=
        ⟨formMatrix (θ'.equivFun.symm a.1), formMatrix (θ'.equivFun.symm a.2.1), a.2.2⟩
      S.IsMajorized form ∧ form.logBound ≤ 2*S.deg + 1 +
        2*Real.log (320*(p : ℝ)*(m+1 : ℕ)*√(periodRootLog (m+1) : ℝ)) := by
  let T := periodMultiplicationTable p (fun i => (A' i).image ZMod.val)
  let D : Matrix (Fin (m+1)) (Fin (m+1)) ℚ := .of (periodSharpRows p (m+1) (writeCells A'))
  let h := (periodWrittenDeterminant T x).2 0 0
  let H := θ'.equivFun.symm h
  let I := ∏ j, U.ideal j
  let W := (U.weyl (1 • Shape.ω 4 4)).lat.reindex (determinantCoordinate 1)
  let r := periodPowerMajorizedTriple T h 1 ans
  let form : MForm F (Fin 1) :=
    ⟨formMatrix (θ'.equivFun.symm r.1), formMatrix (θ'.equivFun.symm r.2.1), r.2.2⟩
  change (writtenDeterminantDescent p T D x).Out answers (some ans) →
    S.IsMajorized form ∧ _
  intro out
  have result := (writtenDeterminantDescent_spec hz pres size realField v₀ x U hx answers).1.sure _ out ans rfl
  obtain ⟨pos, exactLine⟩ := periodWrittenDeterminant_weyl hz pres size v₀ x U hx 1
  have line : W = powerLine I H pos 1 := exactLine
  have sameLine : S.toHermitianLattice = powerLine I H pos 1 := same.trans line
  have deg : S.deg = U.lat.deg := by
    rw [same, ((U.weyl (1 • Shape.ω 4 4)).lat.rk_deg_reindex (determinantCoordinate 1)).2,
      U.deg_weyl_top, Nat.cast_one, one_mul]
  have good : PeriodPowerMajorized θ' I H pos 1 ans := by
    have isInt : (powerLine I H pos 1).IsIntegralForm (formMatrix (θ'.equivFun.symm ans.1)) := line ▸ result.1
    refine ⟨isInt,result.2.1,?_⟩
    intro v
    have test := result.2.2.1 v
    change W.IsAtMostAt v ((formMatrix (θ'.equivFun.symm ans.1)).map v)
      ((ans.2 : ℝ) • W.metric.gram v) at test
    rw [line] at test
    let M := powerLine I H pos 1
    have ne : I ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => U.ne j
    have : M.Full := HermitianLattice.full_ofIdeals (fun _ => pow_ne_zero _ ne) _
    have mem : (fun _ : Fin 1 => (1 : ℝ)) ∈ M.spaceAt v := by
      rw [HermitianLattice.spaceAt_eq, HermitianLattice.fiber_eq_top]
      trivial
    simpa [formMatrix, dotProduct, mulVec, M, powerLine, HermitianLattice.ofIdeals, Metric.ofE, Metric.ofReal,
      smul_eq_mul, H] using test _ mem
  refine ⟨periodPowerMajorized_isMajorized hz pres size I h pos 1 S sameLine ans good, ?_⟩
  rw [deg]
  exact result.2.2.2

end PrimeFiltration.RankOne
