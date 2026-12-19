import SubexponentialFiltration.HorizontalLine
import SubexponentialFiltration.WrittenParentBasis
import PrimeFiltration.SmoothTotientTowerLine

namespace SubexponentialFiltration

open QL QL.P01 QL.RankTwo PrimeFiltration OneField NumberField Module Matrix

/-- Translate a rational row in the integral parent coordinates to a
written vector over the real field. -/
def writtenLineVector {n : ℕ} (x : WrittenLattice n 2) (row : Fin (2*n) → ℚ) :
    Fin 2 → Fin n → ℚ :=
  ∑ i, row i • periodParentRows x i

noncomputable instance writtenLineDecidable {n : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (one : Fin n → ℚ) (w : WrittenShearQuery n) (z : Fin n → ℚ) :
    Decidable (tablePlaneLineAccept T one w z) := by
  unfold tablePlaneLineAccept
  infer_instance

noncomputable def checkedLineFromRows {u n : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (one : Fin n → ℚ) (w : WrittenShearQuery n) (x : WrittenLattice n 2)
    (B : Matrix (Fin u) (Fin (2*n)) ℚ) : Option (Fin n → ℚ) := do
  let v ← (List.ofFn fun i => writtenLineVector x (B i)).find? (fun v => decide (v 1 ≠ 0))
  let z := periodProduct T (v 0) (tableScalarInverse T (v 1))
  if tablePlaneLineAccept T one w z then some z else none

theorem checkedLineFromRows_sound {u n : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (one : Fin n → ℚ) (w : WrittenShearQuery n) (x : WrittenLattice n 2)
    (B : Matrix (Fin u) (Fin (2*n)) ℚ) {z : Fin n → ℚ}
    (h : checkedLineFromRows T one w x B = some z) : tablePlaneLineAccept T one w z := by
  unfold checkedLineFromRows at h
  cases eq : (List.ofFn fun i => writtenLineVector x (B i)).find? (fun v => decide (v 1 ≠ 0)) with
  | none =>
    rw [eq] at h
    contradiction
  | some v =>
    rw [eq] at h
    let a := periodProduct T (v 0) (tableScalarInverse T (v 1))
    change (if tablePlaneLineAccept T one w a then some a else none) = some z at h
    split at h
    · obtain rfl := Option.some.inj h
      assumption
    · contradiction

set_option maxHeartbeats 2400000 in
theorem checkedLineFromRows_complete {u n : ℕ}
    {K : Type} [Field K] [NumberField K] {F : IntermediateField ℚ K} [IsTotallyReal F]
    {θ : Basis (Fin n) ℚ F} {T : Fin n → Fin n → Fin n → ℚ}
    (hT : IsMultiplicationTable θ T) (one : Fin n → ℚ) (hOne : θ.equivFun.symm one = 1)
    (B₀ : Basis (Fin n) ℤ (𝓞 F)) (hB₀ : ∀ i, (B₀ i : F) = θ i)
    (w : WrittenShearQuery n) (hw : ValidShear w) (rLarge : 1 ≤ w.1)
    (x : WrittenLattice n 2) (B : Matrix (Fin u) (Fin (2*n)) ℚ)
    (Y : (decodeShear θ w hw).lat.Saturated) (rank : moduleRank Y.1 = 1)
    (strict : (decodeShear θ w hw).kappa < (decodeShear θ w hw).lat.metric.degree Y.1)
    (span : Submodule.span F (Set.range fun i =>
        periodReadTableau θ (Equiv.refl _) (writtenLineVector x (B i))) = Y.span) :
    (checkedLineFromRows T one w x B).isSome := by
  classical
  let q := decodeShear θ w hw
  let rows i := writtenLineVector x (B i)
  let read := periodReadTableau θ (Equiv.refl (Fin 2))
  have found : ((List.ofFn rows).find? (fun v => decide (v 1 ≠ 0))).isSome := by
    by_contra missing
    have zero (i : Fin u) : rows i 1 = 0 := by
      by_contra bad
      exact missing (List.find?_isSome.mpr ⟨rows i,List.mem_ofFn.mpr ⟨i,rfl⟩,by simp [bad]⟩)
    have ker : Y.span ≤ LinearMap.ker (LinearMap.proj 1 : (Fin 2 → F) →ₗ[F] F) := by
      rw [← span]
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      change θ.equivFun.symm (rows i 1) = 0
      rw [zero,map_zero]
    have ex : ∃ v : Y.1, v.1 ≠ 0 := by
      by_contra! h
      have bot : Y.1 = ⊥ := le_antisymm
        (fun z hz => (Submodule.mem_bot (R := 𝓞 F)).mpr (h ⟨z,hz⟩)) bot_le
      rw [bot] at rank
      rw [moduleRank_bot] at rank
      omega
    obtain ⟨v,nz⟩ := ex
    have snd : v.1 1 = 0 := ker (Submodule.subset_span v.2)
    have horiz := plane_horizontal_degree q.r_pos q.t rank v.2 nz snd
    have cut : 0 ≤ q.kappa := by
      exact div_nonneg (Real.log_nonneg (by exact_mod_cast q.one_le_x)) (by norm_num)
    have rlog : 0 ≤ Real.log (q.r : ℝ) := Real.log_nonneg (by exact_mod_cast rLarge)
    change q.kappa < (plane q.r_pos q.t).metric.degree Y.1 at strict
    rw [horiz] at strict
    linarith
  obtain ⟨v,chosen⟩ := Option.isSome_iff_exists.mp found
  have vnz : v 1 ≠ 0 := of_decide_eq_true (List.find?_some (p := fun v : Fin 2 → Fin n → ℚ => decide (v 1 ≠ 0)) chosen)
  obtain ⟨j,jeq⟩ := List.mem_ofFn.mp (List.mem_of_find?_eq_some chosen)
  have vm : read v ∈ Y.span := span ▸ Submodule.subset_span (Set.mem_range.mpr ⟨j,congrArg read jeq⟩)
  have snd : read v 1 ≠ 0 := fun eq => vnz (θ.equivFun.symm.injective (eq.trans (map_zero _).symm))
  let z := periodProduct T (v 0) (tableScalarInverse T (v 1))
  have ratio : θ.equivFun.symm z = read v 0 / read v 1 := by
    rw [show θ.equivFun.symm z = _ from decode_periodProduct_of_table hT _ _,tableScalarInverse_eq hT _ vnz]
    rw [div_eq_mul_inv]
    rfl
  have vector : ![θ.equivFun.symm z,(1 : F)] = (read v 1)⁻¹ • read v := by
    ext i
    fin_cases i
    · simp [ratio,div_eq_mul_inv,mul_comm]
    · simp [snd]
  have line : Submodule.span F {![θ.equivFun.symm z,(1 : F)]} = Y.span := by
    have here : ![θ.equivFun.symm z,(1 : F)] ∈ Y.span := vector ▸ Y.span.smul_mem _ vm
    apply Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr here)
    rw [show finrank F Y.span = 1 from rank,finrank_span_singleton]
    exact fun zero => one_ne_zero (congrFun zero 1)
  have accepted : tablePlaneLineAccept T one w z := by
    apply (SubexponentialFiltration.planeLineAccept_iff hT one hOne B₀ hB₀ w hw z).mpr
    rw [line]
    refine ⟨rank,?_⟩
    have eq := congrArg Subtype.val Y.saturatedCut_span
    change (decodeShear θ w hw).lat.intersection Y.span = Y.1 at eq
    rw [eq]
    exact strict
  unfold checkedLineFromRows
  rw [show (List.ofFn (fun i => writtenLineVector x (B i))).find? _ = some v from chosen]
  change (if tablePlaneLineAccept T one w z then some z else none).isSome = true
  rw [ite_eq_left accepted,Option.isSome_some]

end SubexponentialFiltration
