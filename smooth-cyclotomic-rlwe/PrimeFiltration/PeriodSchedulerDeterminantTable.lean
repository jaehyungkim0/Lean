import PrimeFiltration.PeriodSchedulerDeterminant
import QL.Text.Alg.Loops.Attempts

namespace PrimeFiltration.OneField

open QL QL.P01 QL.Shape QL.Approx QL.Boot Module NumberField Matrix RankOne
open scoped ENNReal

private theorem cast_constant_majorant {n δ : ℕ} {ν μ : Shape δ} (h : ν = μ)
    (b : (Fin n → ℚ) × (Fin n → ℚ) × ℚ) :
    cast (congrArg (fun sh => WrittenNormalizedMajorant n (writtenShapeRank sh)) h)
      (fun _ _ => b.1, fun _ _ => b.2.1, b.2.2) = (fun _ _ => b.1, fun _ _ => b.2.1, b.2.2) := by
  subst μ
  rfl

/-- Pack answers from determinant powers 1 through D into the scheduler table. -/
noncomputable def periodDeterminantTable {n δ D : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (x : WrittenLattice n δ) (entries : List ((Fin n → ℚ) × ℚ))
    (ν : upTo δ D) : WrittenNormalizedMajorant n (writtenShapeRank ν.1) := by
  classical
  exact if h : ν.1.cols • ω δ δ = ν.1 then
    cast (congrArg (fun μ => WrittenNormalizedMajorant n (writtenShapeRank μ)) h)
      (periodSchedulerDeterminantEntry T x ν.1.cols (entries[ν.1.cols-1]?.getD (0,0)))
  else (0,0,0)

/-- The indexed scalar calls used to initialize the determinant table. -/
noncomputable def periodDeterminantCalls {n δ : ℕ} (p D : ℕ)
    (T : Fin (n+1) → Fin (n+1) → Fin (n+1) → ℚ) (V : Matrix (Fin (n+1)) (Fin (n+1)) ℚ)
    (x : WrittenLattice (n+1) δ) : Alg SamplingAndCoins (Option (List ((Fin (n+1) → ℚ) × ℚ))) :=
  Alg.mapTry (List.range' 1 D) fun k =>
    Alg.tries ((D+1).size+3) (writtenDeterminantPowerDescent p T V x k)

variable {p n δ : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin (n+1)) ℚ F} {A : Fin (n+1) → Finset (ZMod p)} [IsTotallyReal F]

set_option maxHeartbeats 2150000 in
theorem periodDeterminantCalls_spec [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]
    {η : ℝ} {Θ : ℚ} (P : Setting Const.boot (periodCalibration p (n+1)) δ η)
    (calibration : P.cQ = 22 * Real.log Θ)
    (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ F θ A)
    (size : ∀ i, (A i).card = finrank F K)
    (realField : ∀ w : F →+* ℂ, ∃ v : F →+* ℝ, w = Complex.ofRealHom.comp v)
    (U : LatData F (Fin δ)) (x : WrittenLattice (n+1) δ) (hx : IsEncodingOf θ x U.lat) (v₀ : Place F)
    (answers : AllowedAnswers SamplingAndCoins) :
    let X := periodComputedShapeModel P calibration hz pres size realField U x hx v₀
    let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
    let V : Matrix (Fin (n+1)) (Fin (n+1)) ℚ := .of (periodSharpRows p (n+1) (writeCells A))
    let run := periodDeterminantCalls p P.D T V x
    run.Abides answers (OnInstance (n+1)) (fun out => ∀ a ∈ out, X.Ones (periodDeterminantTable T x a)) ∧
      run.prob gauss (· = none) ≤ 1/8 := by
  intro X T V run
  let R := periodShapeKit p T x (WrittenSaturated θ U.lat) WrittenSaturated.rank
    (fun W => writtenDegreeCorners T x.2 (W.map Subtype.val))
    (periodPolygonBound (n+1) (periodCalibration p (n+1)) δ P.M Θ)
  let trial (k : ℕ) := writtenDeterminantPowerDescent p T V x k
  let attempt (k : ℕ) := Alg.tries ((P.D+1).size+3) (trial k)
  let spec k := periodSchedulerDeterminantEntry_spec P calibration hz pres size realField U x hx v₀ k answers
  have calls : run.Asks answers (OnInstance (n+1)) := Alg.Asks.mapTry fun k _ => (spec k).1.asks.tries
  refine ⟨⟨?_,calls⟩,?_⟩
  · intro o hOut a ha
    have relation := Alg.out_mapTry (f := attempt) (ha ▸ hOut)
    intro k k0 kD
    let μ := k • ω δ δ
    let m := k-1
    have hcols : μ.cols = k := by
      unfold μ
      rw [cols_smul, cols_ω (two_pos.trans_le P.two_le_δ) le_rfl, mul_one]
    have hne : μ ≠ 0 := by
      intro eq
      rw [eq, cols_zero] at hcols
      omega
    have idx : m < (List.range' 1 P.D).length := by simp [m]; omega
    have aidx : m < a.length := by rw [← relation.length_eq]; exact idx
    have lhs : (List.range' 1 P.D)[m] = k := by simp [List.getElem_range', m]; omega
    have h : (attempt k).Out answers (some a[m]) := by
      rw [← lhs]
      exact relation.get idx aidx
    have accepted := (spec k).1.sure _ (Alg.out_tries h) a[m] rfl
    have get := Kit.Tab.get_eq (R := R) (periodDeterminantTable T x a : R.Tab P.D) hne (hcols.trans_le kD)
    change X.Maj (Kit.Tab.get (R := R) (D := P.D) (periodDeterminantTable T x a) μ) ∧
      X.lb (Kit.Tab.get (R := R) (D := P.D) (periodDeterminantTable T x a) μ) ≤ _
    rw [get]
    have val : (periodDeterminantTable T x a) ⟨μ,mem_upTo.2 (hcols.trans_le kD)⟩ =
        periodSchedulerDeterminantEntry T x k a[m] := by
      have cols : (k • ω δ δ).cols = k := hcols
      have inList : k-1 < a.length := aidx
      simp [periodDeterminantTable, periodSchedulerDeterminantEntry, cast_constant_majorant, cols, μ, m, inList]
      rfl
    rw [val]
    exact accepted
  · have fail : ∀ k ∈ List.range' 1 P.D, (attempt k).prob gauss (· = none) ≤ (1/2)^((P.D+1).size+3) :=
      fun k _ => Alg.prob_tries (spec k).2
    refine (Alg.prob_mapTry fail).trans ?_
    have d : (P.D : ℝ≥0∞) ≤ 2^(P.D+1).size := by
      exact_mod_cast (Nat.le_succ P.D).trans (Nat.lt_size_self (P.D+1)).le
    simp only [List.length_range']
    calc
      _ ≤ (2 : ℝ≥0∞)^(P.D+1).size * (1/2)^((P.D+1).size+3) := by gcongr
      _ = _ := by
        rw [pow_add, ← mul_assoc, ← mul_pow]
        have cancel : (2 : ℝ≥0∞) * (1/2) = 1 := by
          rw [one_div, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
        rw [cancel]
        norm_num [← ENNReal.inv_pow]

end PrimeFiltration.OneField
