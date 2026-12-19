import QL.Lattice.Hermitian.Filtration.Scale

namespace SubexponentialFiltration

open QL Module NumberField

noncomputable def planeMaximum {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    (M : HermitianLattice F (Fin 2)) : ℝ :=
  max 0 M.muMax.toReal

theorem planeMaximum_spec {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    (M : HermitianLattice F (Fin 2)) [M.Full] (degree : M.deg ≤ 0) :
    let u := planeMaximum M
    0 ≤ u ∧
    (∀ W : M.Saturated, moduleRank W.1 = 1 → M.metric.degree W.1 ≤ u) ∧
    ∀ t : ℝ, 0 ≤ t → (∀ W : M.Saturated, moduleRank W.1 = 1 → M.metric.degree W.1 ≤ t) → u ≤ t := by
  intro u
  obtain ⟨c, hc⟩ := M.exists_muMax_eq (show 1 ≤ M.rank by rw [M.rk_fin]; decide)
  have eq : u = max 0 c := by simp [u,planeMaximum,hc]
  have upper (W : M.Saturated) (hW : moduleRank W.1 = 1) : M.metric.degree W.1 ≤ c := by
    have h := M.deg_line_le_muMax hW
    rw [hc] at h
    exact EReal.coe_le_coe_iff.mp h
  refine ⟨eq ▸ le_max_left _ _,fun W hW => (upper W hW).trans (eq ▸ le_max_right _ _),?_⟩
  intro t ht all
  rw [eq,max_le_iff]
  refine ⟨ht,?_⟩
  have ne : (⊥ : M.Saturated) < ⊤ := by
    apply lt_of_le_of_ne bot_le
    intro e
    have h := congrArg M.degree.rk e
    rw [M.degree.rk_bot,M.degree_rk_top,M.rk_fin] at h
    omega
  obtain ⟨W,notBot,_,slope⟩ := M.degree.exists_muMaxOn_eq ne
  change M.muMax = M.degree.slope ⊥ W at slope
  rw [hc,M.degree_slope_bot] at slope
  have rwpos : 0 < moduleRank W.1 := by
    have h := M.degree.rk_strictMono notBot
    rwa [M.degree.rk_bot] at h
  by_cases top : W = ⊤
  · subst W
    have deg : c = M.deg / 2 := by
      apply EReal.coe_eq_coe_iff.mp
      rw [slope]
      change ((M.deg / (M.rank : ℝ) : ℝ) : EReal) = _
      rw [M.rk_fin]
      rfl
    exact deg ▸ (div_nonpos_of_nonpos_of_nonneg degree (by norm_num)).trans ht
  · have rkLt : moduleRank W.1 < 2 := by
      have h := M.degree.rk_strictMono (lt_top_iff_ne_top.mpr top)
      rwa [M.degree_rk_top,M.rk_fin] at h
    have rk : moduleRank W.1 = 1 := by omega
    have deg : c = M.metric.degree W.1 := by
      apply EReal.coe_eq_coe_iff.mp
      simpa only [Metric.submoduleSlope,rk,Nat.cast_one,div_one] using slope
    exact deg ▸ all W rk

theorem planeMaximum_attains_positive {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    (M : HermitianLattice F (Fin 2)) [M.Full] (degree : M.deg ≤ 0) (pos : 0 < planeMaximum M) :
    ∃ W : M.Saturated, moduleRank W.1 = 1 ∧ M.metric.degree W.1 = planeMaximum M := by
  obtain ⟨c,hc⟩ := M.exists_muMax_eq (show 1 ≤ M.rank by rw [M.rk_fin]; decide)
  have eq : planeMaximum M = max 0 c := by simp [planeMaximum,hc]
  have cpos : 0 < c := by
    rw [eq,lt_max_iff] at pos
    exact pos.resolve_left (lt_irrefl _)
  have ne : (⊥ : M.Saturated) < ⊤ := by
    apply lt_of_le_of_ne bot_le
    intro e
    have h := congrArg M.degree.rk e
    rw [M.degree.rk_bot,M.degree_rk_top,M.rk_fin] at h
    omega
  obtain ⟨W,notBot,_,slope⟩ := M.degree.exists_muMaxOn_eq ne
  change M.muMax = M.degree.slope ⊥ W at slope
  rw [hc,M.degree_slope_bot] at slope
  have rwpos : 0 < moduleRank W.1 := by
    have h := M.degree.rk_strictMono notBot
    rwa [M.degree.rk_bot] at h
  have top : W ≠ ⊤ := by
    intro e
    subst W
    have hz : c = M.deg / 2 := by
      apply EReal.coe_eq_coe_iff.mp
      rw [slope]
      change ((M.deg / (M.rank : ℝ) : ℝ) : EReal) = _
      rw [M.rk_fin]
      rfl
    exact (not_lt_of_ge ((div_nonpos_of_nonpos_of_nonneg degree (by norm_num)))) (hz ▸ cpos)
  have rkLt : moduleRank W.1 < 2 := by
    have h := M.degree.rk_strictMono (lt_top_iff_ne_top.mpr top)
    rwa [M.degree_rk_top,M.rk_fin] at h
  have r : moduleRank W.1 = 1 := by omega
  have deg : c = M.metric.degree W.1 := by
    apply EReal.coe_eq_coe_iff.mp
    simpa only [Metric.submoduleSlope,r,Nat.cast_one,div_one] using slope
  exact ⟨W,r, (eq.trans (max_eq_right cpos.le)).symm ▸ deg.symm⟩

theorem distinctPlaneLines_degree {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    (M : HermitianLattice F (Fin 2)) [M.Full] {Y W : M.Saturated}
    (ry : moduleRank Y.1 = 1) (rw' : moduleRank W.1 = 1) (ne : Y ≠ W) :
    M.metric.degree Y.1 + M.metric.degree W.1 ≤ M.deg := by
  have no (h : Y ≤ W) : False := ne (HermitianLattice.Saturated.eq_of_le_of_rk_le h (rw'.trans ry.symm).le)
  have meet : Y ⊓ W = ⊥ := by
    have h : Y ⊓ W < Y := lt_of_le_of_ne inf_le_left (fun eq => no (eq ▸ inf_le_right))
    have rk : moduleRank (Y ⊓ W).1 < moduleRank Y.1 := M.degree.rk_strictMono h
    rw [ry] at rk
    exact (HermitianLattice.Saturated.eq_of_le_of_rk_le bot_le
      (a := (⊥ : M.Saturated)) (b := Y ⊓ W) (by omega)).symm
  have join : Y ⊔ W = ⊤ := by
    have h : W < Y ⊔ W := lt_of_le_of_ne le_sup_right (fun eq => no (eq.symm ▸ le_sup_left))
    have rk : moduleRank W.1 < moduleRank (Y ⊔ W).1 := M.degree.rk_strictMono h
    rw [rw'] at rk
    apply HermitianLattice.Saturated.eq_of_le_of_rk_le le_top
    change M.degree.rk ⊤ ≤ moduleRank (Y ⊔ W).1
    rw [M.degree_rk_top,M.rk_fin]
    omega
  have le := M.deg_add_deg_le Y W
  rw [meet,join] at le
  change _ ≤ M.metric.degree ⊥ + M.deg at le
  rwa [Metric.deg_bot,zero_add] at le

end SubexponentialFiltration
