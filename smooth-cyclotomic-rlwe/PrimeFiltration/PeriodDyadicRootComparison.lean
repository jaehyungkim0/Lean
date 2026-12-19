import PrimeFiltration.PeriodSquareComparison
import PrimeFiltration.PeriodDyadicSchedulerHandler

namespace PrimeFiltration.OneField

open QL QL.P01 QL.Shape QL.Approx QL.Boot Module NumberField Matrix

/-- The two comparisons of the square-root output with the Weyl metric. -/
noncomputable def PeriodRootComparison {n δ : ℕ} {F : Type} [Field F] [NumberField F]
    (θ : Basis (Fin n) ℚ F) (U : LatData F (Fin δ)) {ν : Shape δ}
    (c : WrittenNormalizedMajorant n (writtenShapeRank ν)) : Prop :=
  let m := (decodeWeylMajorant θ ⟨ν,c⟩).2
  let T := (U.weylN ν).T
  TotLe (((3 / 10 * m.s : ℚ) : F) • T) ((dimV ν : F) • m.φ) ∧
    TotLe ((dimV ν : F) • m.φ) ((m.s : F) • T)

variable {p n δ : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ F} {A : Fin n → Finset (ZMod p)} [IsTotallyReal F]
    [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]

set_option maxHeartbeats 1600000 in
theorem periodSchedulerRoot_comparison (hz : IsPrimitiveRoot ζ p)
    (pres : IsPeriodPresentation ζ F θ A) (size : ∀ i, (A i).card = finrank F K)
    (realField : ∀ w : F →+* ℂ, ∃ v : F →+* ℝ, w = Complex.ofRealHom.comp v)
    (U : LatData F (Fin δ)) (x : WrittenLattice n δ) (hx : IsEncodingOf θ x U.lat) (v₀ : Place F)
    (hδ : 0 < δ) (ν : Shape δ)
    (children : (a : Path ν ν) → WrittenNormalizedMajorant n (writtenShapeRank a.shape))
    (majorized : ∀ a, (U.weylN a.shape).IsMajorized ((decodeWeylMajorant θ ⟨a.shape,children a⟩).2))
    (ans : AllowedAnswers SamplingAndCoins) :
    (periodSchedulerRoot p (writeCells A) x ν children).Sure ans
      (fun out => ∀ c ∈ out, PeriodRootComparison θ U (ν := ν) c) := by
  let major a := (decodeWeylMajorant θ ⟨(a : Path ν ν).shape, children a⟩).2
  let e := Enumeration.equiv (SST ν)
  let f (a : Path ν ν) := Enumeration.equiv (SST a.shape)
  have φ (a : Path ν ν) : (children a).1.map θ.equivFun.symm = (major a).φ.submatrix (f a) (f a) := by
    ext i j
    simp [major, decodeWeylMajorant, decodeTableauForm, f]
  have G (a : Path ν ν) : (children a).2.1.map θ.equivFun.symm = (major a).G.submatrix (f a) (f a) := by
    ext i j
    simp [major, decodeWeylMajorant, decodeTableauForm, f]
  obtain ⟨D,hD⟩ := Finite.exists_le fun a : Path ν ν => writtenShapeRank a.shape * n
  exact writtenSquare_comparison hz pres size realField x U hx v₀ hδ e f
    (fun a => ((children a).1,(children a).2.1)) major hD majorized φ G ans

/-- The scheduler can track the stronger property without changing any
written program. Only the predicate on accepted root answers is refined. -/
noncomputable def periodDyadicComparisonModel
    {N : ℕ} {η : ℝ} {Θ : ℚ} (P : Setting Const.boot N δ η)
    (calibration : P.cQ = 22 * Real.log Θ)
    (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ F θ A)
    (size : ∀ i, (A i).card = finrank F K)
    (realField : ∀ w : F →+* ℂ, ∃ v : F →+* ℝ, w = Complex.ofRealHom.comp v)
    (U : LatData F (Fin δ)) (x : WrittenLattice n δ) (hx : IsEncodingOf θ x U.lat)
    (v₀ : Place F) :
    let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
    Model (periodDyadicShapeKit p T x (WrittenSaturated θ U.lat) WrittenSaturated.rank
      (fun W => writtenDegreeCorners T x.2 (W.map Subtype.val))
      (periodPolygonBound n N δ P.M Θ)) P U.lat.degree := by
  intro T
  let X := periodDyadicShapeModel P calibration hz pres size realField U x hx v₀
  exact { X with Root := fun {ν} c => X.Root c ∧ PeriodRootComparison θ U (ν := ν) c }

end PrimeFiltration.OneField
