import SubexponentialFiltration.PlaneMaximum
import SubexponentialFiltration.ResidueIndexGap

namespace SubexponentialFiltration

open QL NumberField Module

private theorem subPlane_cut_sameSpan {F : Type} [Field F] [NumberField F] {M M' : HermitianLattice F (Fin 2)}
    [M.Full] (sub : M'.carrierModule ≤ M.carrierModule) (W : M'.Saturated) :
    let W' := M.saturatedCut W.span
    W.1 ≤ W'.1 ∧ moduleRank W'.1 = moduleRank W.1 := by
  intro W'
  have inc : W.1 ≤ W'.1 := fun z hz => M.mem_intersection.mpr ⟨sub (W.2.le hz),Submodule.subset_span hz⟩
  have span : W'.span = W.span := by
    apply le_antisymm
    · exact Submodule.span_le.mpr fun z hz => (M.mem_intersection.mp hz).2
    · exact Submodule.span_mono inc
  exact ⟨inc,congrArg (fun S : Submodule F (Fin 2 → F) => finrank F S) span⟩

/-- The correct chart keeps the maximum. A wrong chart loses at least
one prime factor in the distinguished line, while any other line is
bounded by supermodularity even before the modification. -/
theorem chartDegreeGap {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    (M M' : HermitianLattice F (Fin 2)) [M.Full] [M'.Full]
    (sub : M'.carrierModule ≤ M.carrierModule) (metric : M'.metric = M.metric)
    (degree : M.deg ≤ 0)
    (Y : M.Saturated) (rank : moduleRank Y.1 = 1)
    (pos : 0 < M.metric.degree Y.1) {p e : ℕ} (hp : p.Prime)
    (kill : ∀ x ∈ M.carrierModule, p^e • x ∈ M'.carrierModule) :
    let u := M.metric.degree Y.1
    (Y.1 ≤ M'.carrierModule → planeMaximum M' = u) ∧
      (¬ Y.1 ≤ M'.carrierModule → planeMaximum M' ≤ max 0 (u-Real.log (p : ℝ)/finrank ℚ F)) := by
  intro u
  have rankeq : moduleRank M'.carrierModule = moduleRank M.carrierModule := M'.rk_fin.trans M.rk_fin.symm
  have deg' : M'.deg ≤ 0 := by
    change M'.metric.degree M'.carrierModule ≤ 0
    rw [metric]
    exact (M.metric.deg_le_of_rk_eq M.finitelyGenerated sub rankeq).trans degree
  have max' := planeMaximum_spec M' deg'
  have outer (W : M'.Saturated) (r : moduleRank W.1 = 1) :
      let Z := M.saturatedCut W.span
      W.1 ≤ Z.1 ∧ moduleRank Z.1 = 1 ∧ M'.metric.degree W.1 ≤ M.metric.degree Z.1 := by
    intro Z
    obtain ⟨inc,same⟩ := subPlane_cut_sameSpan sub W
    refine ⟨inc,same.trans r,?_⟩
    rw [metric]
    exact M.metric.deg_le_of_rk_eq (M.fg_of_le Z.2.le) inc same.symm
  have other {Z : M.Saturated} (r : moduleRank Z.1 = 1) (ne : Z ≠ Y) :
      M.metric.degree Z.1 ≤ -u := by
    have h := distinctPlaneLines_degree M rank r ne.symm
    dsimp only [u]
    linarith only [h,degree]
  constructor
  · intro keep
    let W := M'.saturatedCut Y.span
    have same : W.1 = Y.1 := by
      ext z
      constructor
      · intro h
        have hh := M'.mem_intersection.mp h
        have out := M.mem_intersection.mpr ⟨sub hh.1,hh.2⟩
        change z ∈ (M.saturatedCut Y.span).1 at out
        rwa [Y.saturatedCut_span] at out
      · intro h
        exact M'.mem_intersection.mpr ⟨keep h,Submodule.subset_span h⟩
    have lower := max'.2.1 W (same ▸ rank)
    rw [same,metric] at lower
    apply le_antisymm _ lower
    apply max'.2.2 _ pos.le
    intro V r
    let Z := M.saturatedCut V.span
    obtain ⟨_,rz,le⟩ := outer V r
    by_cases eq : Z = Y
    · change M'.metric.degree V.1 ≤ M.metric.degree Z.1 at le
      rwa [eq] at le
    · exact le.trans ((other rz eq).trans (by linarith only [pos] : -u ≤ u))
  · intro drop
    apply max'.2.2 _ (le_max_left _ _)
    intro W r
    let Z := M.saturatedCut W.span
    obtain ⟨inc,rz,le⟩ := outer W r
    by_cases eq : Z = Y
    · have inc' : W.1 ≤ Y.1 := eq ▸ inc
      have lt : W.1 < Y.1 := lt_of_le_of_ne inc' (fun e' => drop (e' ▸ W.2.le))
      have kill' (z : Fin 2 → F) (hz : z ∈ Y.1) : p^e • z ∈ W.1 := by
        have sp : Y.span = W.span := by
          rw [← eq]
          apply le_antisymm
          · exact Submodule.span_le.mpr (fun x hx => (M.mem_intersection.mp hx).2)
          · exact Submodule.span_mono inc
        have m : p^e • z ∈ M'.carrierModule := kill _ (Y.2.le hz)
        have v : p^e • z ∈ W.span := sp ▸ nsmul_mem (Submodule.subset_span hz) _
        have total := M'.mem_intersection.mpr ⟨m,v⟩
        change p^e • z ∈ (M'.saturatedCut W.span).1 at total
        rwa [W.saturatedCut_span] at total
      rw [metric]
      exact (primePower_degree_gap M.metric hp (M.fg_of_le Y.2.le) lt (r.trans rank.symm) kill').trans
        (le_max_right _ _)
    · exact le.trans ((other rz eq).trans ((show -u ≤ 0 by linarith only [pos]).trans (le_max_left _ _)))

end SubexponentialFiltration
