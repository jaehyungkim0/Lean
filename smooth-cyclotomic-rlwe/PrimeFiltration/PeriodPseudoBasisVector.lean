import PrimeFiltration.PeriodPseudoBasisAssembly
import PrimeFiltration.PeriodPseudoBasisPrefixCost

namespace PrimeFiltration.OneField

open QL QL.P01 Matrix Module NumberField
open scoped Pointwise

/-- Generators in the written coordinates of the projected prefix ideal. -/
noncomputable def periodPrefixIdealRows {n δ : ℕ}
    (X : Submodule ℤ (Fin δ → Fin n → ℚ)) (i : Fin δ) : Fin n → Fin n → ℚ :=
  rankBasis n ((periodPrefix X (i.val+1)).map (LinearMap.proj i))

/-- Multiply the inverse ideal and the coordinate prefix using their
additive generators and the written field multiplication table. -/
noncomputable def periodPrefixMultiple {n δ : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (X : Submodule ℤ (Fin δ → Fin n → ℚ)) (i : Fin δ) :
    Submodule ℤ (Fin δ → Fin n → ℚ) :=
  let W := periodPrefix X (i.val+1)
  let a := rankBasis n (writtenPeriodIdealInverse T (periodPrefixIdealRows X i))
  Submodule.span ℤ (Set.range fun j : Fin n × Fin (finrank ℤ W) =>
    fun k => periodProduct T (a j.1) (zgen W j.2 k))

/-- Solve the pivot equation over the computed additive group. -/
noncomputable def periodPrefixVector {n δ : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (X : Submodule ℤ (Fin δ → Fin n → ℚ)) (i : Fin δ) : Fin δ → Fin n → ℚ :=
  zSolve (periodPrefixMultiple T X i) (LinearMap.proj i) (fun _ => -1)

theorem periodPrefixIdealRows_span {n δ : ℕ} {F : Type} [Field F] [NumberField F]
    (θ : Basis (Fin n) ℚ F) {X : Submodule ℤ (Fin δ → Fin n → ℚ)}
    {Y : Submodule (𝓞 F) (Fin δ → F)}
    (hx : X.map (periodReadTableau θ (Equiv.refl (Fin δ))) = Y.restrictScalars ℤ)
    (fgX : X.FG) (fgY : Y.FG) (i : Fin δ) :
    Submodule.span ℤ (Set.range fun j => θ.equivFun.symm (periodPrefixIdealRows X i j)) =
      (periodPrefixIdeal Y i : Submodule (𝓞 F) F).restrictScalars ℤ := by
  let W := (periodPrefix X (i.val+1)).map (LinearMap.proj i)
  have fg : W.FG := (fgX.of_le inf_le_left).map _
  have dim : QCoord.dim (Fin n → ℚ) = n := by
    change Enumeration.card (Fin n) * 1 = n
    simp
  have span : Submodule.span ℤ (Set.range (periodPrefixIdealRows X i)) = W :=
    span_rankBasis fg ((finrank_le_qdim W).trans dim.le)
  let read := θ.equivFun.symm.toLinearMap.restrictScalars ℤ
  have eq := congrArg (Submodule.map read) span
  rw [Submodule.map_span, ← Set.range_comp' (fun t => read t)] at eq
  exact eq.trans (periodPrefixIdeal_map θ hx fgY i)

variable {p n δ : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ F} {A : Fin n → Finset (ZMod p)}
    {X : Submodule ℤ (Fin δ → Fin n → ℚ)} {Y : Submodule (𝓞 F) (Fin δ → F)}

set_option maxHeartbeats 2200000 in
theorem periodPrefixMultiple_map (hz : IsPrimitiveRoot ζ p)
    (pres : IsPeriodPresentation ζ F θ A) (size : ∀ i, (A i).card = finrank F K)
    (hx : X.map (periodReadTableau θ (Equiv.refl (Fin δ))) = Y.restrictScalars ℤ)
    (fgX : X.FG) (fgY : Y.FG) (i : Fin δ) (nz : periodPrefixIdeal Y i ≠ 0) :
    let T := periodMultiplicationTable p (fun j => (A j).image ZMod.val)
    (periodPrefixMultiple T X i).map (periodReadTableau θ (Equiv.refl (Fin δ))) =
      (((↑((periodPrefixIdeal Y i)⁻¹) : Submodule (𝓞 F) F) •
        periodPrefix Y (i.val+1)) : Submodule (𝓞 F) (Fin δ → F)).restrictScalars ℤ := by
  intro T
  let W := periodPrefix X (i.val+1)
  let J := writtenPeriodIdealInverse T (periodPrefixIdealRows X i)
  let read := periodReadTableau θ (Equiv.refl (Fin δ))
  let a := rankBasis n J
  let v := zgen W
  let readF := θ.equivFun.symm.toLinearMap.restrictScalars ℤ
  have fgW : W.FG := fgX.of_le inf_le_left
  have idJ : J.map readF = (↑((periodPrefixIdeal Y i)⁻¹) : Submodule (𝓞 F) F).restrictScalars ℤ :=
    writtenPeriodIdealInverse_spec hz pres size _ nz (periodPrefixIdealRows_span θ hx fgX fgY i)
  have fgJ : J.FG := (Submodule.fg_map_iff readF θ.equivFun.symm.injective).1
    (idJ.symm ▸ NumberFields.fg_grp ((periodPrefixIdeal Y i)⁻¹))
  have dim : QCoord.dim (Fin n → ℚ) = n := by
    change Enumeration.card (Fin n) * 1 = n
    simp
  have sa := congrArg (Submodule.map readF) (span_rankBasis fgJ ((finrank_le_qdim J).trans dim.le))
  rw [Submodule.map_span, ← Set.range_comp' (fun t => readF t)] at sa
  have ha : Submodule.span ℤ (Set.range fun j => readF (a j)) =
      (↑((periodPrefixIdeal Y i)⁻¹) : Submodule (𝓞 F) F).restrictScalars ℤ :=
    sa.trans idJ
  have sv := congrArg (Submodule.map read) (isBasis_zgen fgW).spannedLattice_eq
  rw [Submodule.map_span, ← Set.range_comp' (fun t => read t)] at sv
  have hv : Submodule.span (𝓞 F) (Set.range fun j => read (v j)) = periodPrefix Y (i.val+1) :=
    span_eq_of_span_int (sv.trans (periodPrefix_map θ hx (i.val+1)))
  unfold periodPrefixMultiple
  rw [Submodule.map_span, ← Set.range_comp' (fun t => read t)]
  rw [← span_smul_eq ha hv]
  apply congrArg (Submodule.span ℤ)
  apply congrArg Set.range
  funext j k
  change θ.equivFun.symm (periodProduct T (a j.1) (v j.2 k)) =
    θ.equivFun.symm (a j.1) * θ.equivFun.symm (v j.2 k)
  exact decode_periodProduct hz pres size _ _

set_option maxHeartbeats 2200000 in
/-- The written forward solves give a pseudo-basis with the projected
fractional ideals and the decoded written frame. -/
theorem periodPrefixVector_isPseudoBasis (hz : IsPrimitiveRoot ζ p)
    (pres : IsPeriodPresentation ζ F θ A) (size : ∀ i, (A i).card = finrank F K)
    (hx : X.map (periodReadTableau θ (Equiv.refl (Fin δ))) = Y.restrictScalars ℤ)
    (fgX : X.FG) (fgY : Y.FG) (nz : ∀ i, periodPrefixIdeal Y i ≠ 0) :
    let T := periodMultiplicationTable p (fun j => (A j).image ZMod.val)
    IsPseudoBasis Y (periodPrefixIdeal Y) (fun i =>
      periodReadTableau θ (Equiv.refl (Fin δ)) (periodPrefixVector T X i)) := by
  intro T
  let read := periodReadTableau θ (Equiv.refl (Fin δ))
  have identification (i : Fin δ) := periodPrefixMultiple_map hz pres size hx fgX fgY i (nz i)
  have fg (i : Fin δ) : (periodPrefixMultiple T X i).FG :=
    Submodule.fg_span (Set.finite_range _)
  apply periodPrefix_isPseudoBasis fgY nz
  · intro i
    have mem : read (periodPrefixVector T X i) ∈ (periodPrefixMultiple T X i).map read :=
      Submodule.mem_map_of_mem (zSolve_mem (fg i) _ _)
    exact (identification i).le mem
  · intro i
    let proj : (Fin δ → Fin n → ℚ) →ₗ[ℤ] (Fin n → ℚ) := LinearMap.proj i
    obtain ⟨v, hv, eq⟩ := Submodule.mem_map.1 (periodPrefixInverse_one fgY (nz i))
    obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.1 ((identification i).ge hv)
    have pivot : proj w = fun _ => (-1 : ℚ) := by
      apply θ.equivFun.symm.injective
      change θ.equivFun.symm (w i) = _
      rw [decode_periodOne hz pres]
      exact eq
    have solved := map_zSolve (fg i) (show (fun _ => (-1 : ℚ)) ∈
      (periodPrefixMultiple T X i).map proj from ⟨w,hw,pivot⟩)
    change θ.equivFun.symm (proj (zSolve (periodPrefixMultiple T X i) proj (fun _ => -1))) = 1
    rw [solved, decode_periodOne hz pres]

end PrimeFiltration.OneField
