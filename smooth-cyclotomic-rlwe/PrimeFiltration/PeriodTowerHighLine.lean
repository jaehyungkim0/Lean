import PrimeFiltration.PeriodModificationTransport
import PrimeFiltration.PeriodRelativePlaneCoordinates
import PrimeFiltration.PeriodFirstTermSlope
import PrimeFiltration.PeriodTowerLineReply
import QL.P01.RankTwoOracle.Basic

namespace PrimeFiltration.OneField

open QL QL.RankTwo Matrix Module NumberField

variable {F L : Type} [Field F] [Field L] [NumberField F] [NumberField L]
    [IsTotallyReal F] [IsTotallyReal L] [Algebra F L] {d : ℕ}

/-- Transport the child first term through its recoding and use the slope
gap to validate the upper span and any nonzero vector supplied by that term. -/
theorem periodTowerHighLine (q : Query L) (r1 : 1 ≤ q.r)
    (b : Basis (Fin d) F L) (p : ℕ) (hp : 2 < p)
    (bint : ∀ i, IsIntegral ℤ (b i)) (bnd : ∀ i (w : Place L), |w (b i)| ≤ (p : ℝ))
    (shift : periodRelativeCovolShift F L ≤ Real.log p)
    (R : Matrix (Fin (2*d)) (Fin (2*d)) F) (inj : Function.Injective R.mulVec) :
    let β := periodRelativePlaneBasis b
    let N := periodRelativeRestriction β q.lat q.gram (plane_over q.r_pos q.t)
    ∀ (U : HermitianLattice F (Fin (2*d))), U = N.pull R inj →
    ∀ (C : Finset U.Saturated) (Y : U.Saturated),
      ⊥ ∈ C → ⊤ ∈ C → (∀ W ∈ C, U.degree.IsTerm W) →
      Y ∈ C → Y ≠ ⊥ → (∀ W ∈ C, ⊥ < W → Y ≤ W) →
      (∀ g ≤ U.degree.rk ⊤, U.degree.polygon g ≤ U.degree.polygonOf C g + 3/16) →
      q.kappa + 4 * Real.log (2*(p : ℝ)) < U.degree.slope ⊥ Y →
      ∀ {x : Fin (2*d) → F}, x ∈ Y.1 → x ≠ 0 →
        let y := β.equivFun.symm (R *ᵥ x)
        y 1 ≠ 0 ∧ q.IsLine (Submodule.span L {![y 0 / y 1, 1]}) := by
  intro β N U eq
  subst U
  intro C Y bot top terms mem ynz first poly high x xmem xnz y
  obtain ⟨iso,image⟩ := periodFrame_degreeIso N inj
  have raw := periodFirstTerm_muMin_le_gap (N.pull R inj).degree C bot top terms mem ynz first poly
  have e := iso.slope_eq ⊥ Y
  have target := iso.muMinOn_eq ⊥ Y
  rw [iso.map_bot] at e target
  rw [e, target, ← N.muMin_asLattice] at raw
  have yn : iso Y ≠ ⊥ := fun eq => ynz (iso.toEmb.injective (eq.trans iso.map_bot.symm))
  have p0 : (0 : ℝ) < p := Nat.cast_pos.2 (by omega)
  have lg : Real.log (2*(p : ℝ)) = Real.log 2 + Real.log p := Real.log_mul (by norm_num) p0.ne'
  have lp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ p by omega))
  have l2 : (1/2 : ℝ) ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)
    rw [Real.log_inv] at h
    linarith
  have hSlope : q.kappa + periodRelativeCovolShift F L + Real.log p <
      N.degree.slope ⊥ (iso Y) - (3/16 : ℝ) := by
    rw [e,lg] at high
    linarith
  let S := periodRelativeSpan β (iso Y).1
  let Z := q.lat.saturatedCut S
  have valid0 : moduleRank Z.1 = 1 ∧ q.kappa < q.lat.metric.degree Z.1 :=
    periodRelativeLine_of_high β b q.lat (rk_plane q.r_pos q.t) (deg_plane q.r_pos q.t)
      q.gram (plane_over q.r_pos q.t) (iso Y) yn raw p0 bint bnd q.kappa_nonneg hSlope
  have valid : q.IsLine S := by
    have ranks : moduleRank Z.1 = finrank L S := by
      change finrank L ((q.lat.saturatedCut S).span) = finrank L S
      rw [q.lat.span_saturatedCut S]
    exact ⟨ranks.symm.trans valid0.1,valid0.2⟩
  have ymem : y ∈ S := by
    apply Submodule.subset_span
    refine ⟨R *ᵥ x, ?_, rfl⟩
    change R *ᵥ x ∈ (iso Y).1
    rw [image]
    exact mem_imageUnder.2 ⟨x,xmem,rfl⟩
  have yne : y ≠ 0 := fun hz => xnz (inj (by
    have h := β.equivFun.symm.map_eq_zero_iff.1 hz
    exact h.trans (mulVec_zero R).symm))
  exact periodQuery_line_slope q r1 S valid ymem yne

end PrimeFiltration.OneField
