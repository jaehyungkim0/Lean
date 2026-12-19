import PrimeFiltration.PeriodRelativeSpan
import PrimeFiltration.PeriodRelativeCovolume
import PrimeFiltration.PeriodFirstTermSlope

namespace PrimeFiltration.OneField

open QL Matrix Module NumberField

variable {F L I J A : Type} [Field F] [Field L] [NumberField F] [NumberField L]
  [Algebra F L] [Fintype I] [Fintype J] [Fintype A] [IsTotallyReal F] [IsTotallyReal L]

/-- A first term above the stated threshold gives a saturated upper-field
line of degree greater than the requested cutoff. -/
theorem periodRelativeLine_of_high (β : Basis J F (I → L)) (b : Basis A F L)
    (M : HermitianLattice L I) (rank : M.rank = 2) (deg : M.deg = 0)
    (G : Matrix I I L) (hG : M.metric.Over G)
    (Y : (periodRelativeRestriction β M G hG).Saturated) (Yne : Y ≠ ⊥) {t C cutoff : ℝ}
    (source : (t : EReal) ≤ Y.asLattice.muMin) (Cpos : 0 < C)
    (bint : ∀ i, IsIntegral ℤ (b i)) (bnd : ∀ i (w : Place L), |w (b i)| ≤ C)
    (cutoff0 : 0 ≤ cutoff)
    (high : cutoff + periodRelativeCovolShift F L + Real.log C < t) :
    let Z := M.saturatedCut (periodRelativeSpan β Y.1)
    moduleRank Z.1 = 1 ∧ cutoff < M.metric.degree Z.1 := by
  classical
  intro Z
  let hZ : Z.asLattice.metric.Over G := hG
  let N := periodRelativeRestriction β Z.asLattice G hZ
  have Zne : Z.1 ≠ ⊥ := by
    have Yne' : Y.1 ≠ ⊥ := fun h => Yne (Sat.eq_bot_iff.2 h)
    obtain ⟨y,hy,yne⟩ := (Submodule.ne_bot_iff _).1 Yne'
    let x := β.equivFun.symm y
    have xe : β.equivFun x = y := β.equivFun.apply_symm_apply y
    have xM : x ∈ M.carrierModule := (equivFun_mem_resMod β).1 (xe ▸ Y.2.le hy)
    have xZ : x ∈ Z.1 := ⟨xM, Submodule.subset_span ⟨y,hy,rfl⟩⟩
    exact fun e => yne (xe ▸ (show β.equivFun x = 0 from by
      rw [show x = 0 from e.le xZ, map_zero]))
  have Nne : (⊥ : N.Saturated) < ⊤ := by
    apply bot_lt_iff_ne_bot.2
    intro e
    have nb : N.carrierModule = ⊥ := Sat.eq_bot_iff.1 (show (⊤ : N.Saturated) = ⊥ from e)
    apply Zne
    apply (Submodule.eq_bot_iff _).2
    intro x hx
    exact β.equivFun.map_eq_zero_iff.1 (nb.le ((equivFun_mem_resMod β).2 hx))
  have min := periodRelativeSpan_muMin β b M G hG Y source Cpos bint bnd
  have avg : t - Real.log C ≤ N.slopeOfLattice := by
    have h := (show ((t - Real.log C : ℝ) : EReal) ≤ N.muMin from min).trans
      (N.degree.muMinOn_le_slope le_rfl Nne)
    rw [N.degree_slope_bot] at h
    exact EReal.coe_le_coe_iff.1 h
  change t - Real.log C ≤ N.metric.submoduleSlope (resMod β Z.1) at avg
  rw [periodRelativeRestriction_slope β Z.asLattice G hZ Z.1 Z.asLattice.finitelyGenerated Zne] at avg
  change t - Real.log C ≤ M.metric.submoduleSlope Z.1 + periodRelativeCovolShift F L at avg
  have slope : cutoff < M.metric.submoduleSlope Z.1 := by linarith
  have Zproper : Z ≠ ⊤ := by
    intro e
    rw [e] at slope
    change cutoff < M.deg / (M.rank : ℝ) at slope
    rw [deg, zero_div] at slope
    exact (cutoff0.trans_lt slope).false
  have below := M.degree.rk_strictMono (lt_top_iff_ne_top.2 Zproper)
  rw [M.degree_rk, M.degree_rk_top, rank] at below
  have one : moduleRank Z.1 = 1 := by
    have nz := mt moduleRank_eq_zero_iff.1 Zne
    omega
  exact ⟨one, by simpa [Metric.submoduleSlope, one] using slope⟩

/-- Apply the high-branch reduction to the first nonzero term of the actual
approximate chain. The threshold includes its certified polygon gap. -/
theorem periodRelativeLine_of_first (β : Basis J F (I → L)) (b : Basis A F L)
    (M : HermitianLattice L I) (rank : M.rank = 2) (deg : M.deg = 0)
    (G : Matrix I I L) (hG : M.metric.Over G)
    (Y : (periodRelativeRestriction β M G hG).Saturated)
    (chain : Finset (periodRelativeRestriction β M G hG).Saturated)
    {ε C cutoff : ℝ} (Cpos : 0 < C)
    (bint : ∀ i, IsIntegral ℤ (b i)) (bnd : ∀ i (w : Place L), |w (b i)| ≤ C)
    (cutoff0 : 0 ≤ cutoff)
    (bot : ⊥ ∈ chain) (top : ⊤ ∈ chain)
    (terms : ∀ W ∈ chain, (periodRelativeRestriction β M G hG).degree.IsTerm W)
    (mem : Y ∈ chain) (Yne : Y ≠ ⊥) (first : ∀ W ∈ chain, ⊥ < W → Y ≤ W)
    (poly : let D := (periodRelativeRestriction β M G hG).degree
      ∀ g ≤ D.rk ⊤, D.polygon g ≤ D.polygonOf chain g + ε)
    (high : cutoff + periodRelativeCovolShift F L + Real.log C + ε <
      (periodRelativeRestriction β M G hG).degree.slope ⊥ Y) :
    let Z := M.saturatedCut (periodRelativeSpan β Y.1)
    moduleRank Z.1 = 1 ∧ cutoff < M.metric.degree Z.1 := by
  let N := periodRelativeRestriction β M G hG
  have min := periodFirstTerm_muMin_le_gap N.degree chain bot top terms mem Yne first poly
  rw [← N.muMin_asLattice] at min
  exact periodRelativeLine_of_high β b M rank deg G hG Y Yne min Cpos bint bnd cutoff0 (by linarith)


end PrimeFiltration.OneField
