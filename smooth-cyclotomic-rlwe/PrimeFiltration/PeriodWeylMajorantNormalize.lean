import PrimeFiltration.PeriodWeylMajorantProductCost
import PrimeFiltration.PeriodImprovementNormalizeSpec

namespace PrimeFiltration.OneField

open QL QL.P01 QL.Shape Matrix Module NumberField

/-- Reset any written Weyl majorant at four times its input scale. -/
noncomputable def writtenWeylNormalize {n δ : ℕ} (p : ℕ) (T : Fin n → Fin n → Fin n → ℚ)
    (x : WrittenLattice n δ) (ν : Shape δ) (m : WrittenNormalizedMajorant n (writtenShapeRank ν)) :
    WrittenNormalizedMajorant n (writtenShapeRank ν) :=
  writtenImprovementNormalize p T (writtenWeylMetric T x.2 ν (Enumeration.equiv (SST ν))) (4*m.2.2) m

theorem writtenWeylNormalize_poly {Γ : Ctx} {n δ p : Γ.ι → ℕ} {ν : ∀ i, Shape (δ i)}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {x : ∀ i, WrittenLattice (n i) (δ i)} {m : ∀ i, WrittenNormalizedMajorant (n i) (writtenShapeRank (ν i))}
    (hn : PolyU Γ n) (hδ : PolyU Γ δ) (hp : Poly Γ p) (frame : Flags Γ ν)
    (hT : Poly Γ T) (hx : Poly Γ x) (hm : Poly Γ m) :
    Poly Γ fun i => writtenWeylNormalize (p i) (T i) (x i) (ν i) (m i) :=
  writtenImprovementNormalize_poly hn frame.enum.enumCard hp
    (writtenWeylMetric_poly hn hδ frame hT hx.snd) hT hm.fst hm.snd.fst hm.snd.snd
    ((Poly.const 4).rat_mul hm.snd.snd)

variable {p n δ : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ F} {A : Fin n → Finset (ZMod p)}

set_option maxHeartbeats 1100000 in
theorem writtenWeylNormalize_spec (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ F θ A)
    (size : ∀ i, (A i).card = finrank F K)
    (realField : ∀ w : F →+* ℂ, ∃ v : F →+* ℝ, w = Complex.ofRealHom.comp v)
    (x : WrittenLattice n δ) (U : LatData F (Fin δ)) (hx : IsEncodingOf θ x U.lat) (v₀ : Place F)
    (ν : Shape δ) (m : WrittenNormalizedMajorant n (writtenShapeRank ν))
    (good : (U.weylN ν).IsMajorized (decodeWeylMajorant θ ⟨ν,m⟩).2) :
    let table := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
    let out := writtenWeylNormalize p table x ν m
    let c := (decodeWeylMajorant θ ⟨ν,out⟩).2
    (U.weylN ν).IsMajorized c ∧ c.logBound = (decodeWeylMajorant θ ⟨ν,m⟩).2.logBound + Real.log 4 := by
  let table := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
  let e := Enumeration.equiv (SST ν)
  let H := writtenWeylMetric table x.2 ν e
  have metric : decodeTableauForm θ e H = (U.weylN ν).T := by
    apply decodeTableauForm_of_matrix θ e
    have write := writtenWeylMetric_eq hz pres size x.2 ν e
    dsimp only at write
    rw [writtenLatDataMetric_eq x U hx v₀] at write
    exact write
  refine ⟨writtenImprovementNormalize_spec hz pres size realField e (U.weylN ν)
    H m.1 m.2.1 metric m.2.2 (4*m.2.2) le_rfl good, ?_⟩
  change Real.log ((4*m.2.2 : ℚ) : ℝ) = Real.log (m.2.2 : ℝ) + Real.log 4
  push_cast
  have positive : (0 : ℝ) < m.2.2 := Rat.cast_pos.2 good.s_pos
  rw [Real.log_mul (by norm_num) positive.ne', add_comm]

end PrimeFiltration.OneField
