import PrimeFiltration.PrimePowerResidueRows
import PrimeFiltration.PeriodIdealInverseGroup
import PrimeFiltration.PeriodPseudoBasisVectorCost
import PrimeFiltration.PeriodModificationGram
import PrimeFiltration.PeriodCanonicalIdeal

namespace PrimeFiltration

open QL QL.P01 OneField Matrix Module NumberField
open scoped Pointwise

variable {n : ℕ} {F : Type} [Field F] [NumberField F]
    {θ : Basis (Fin n) ℚ F} {T : Fin n → Fin n → Fin n → ℚ}

/-- Integral coordinates in any rational basis descended from an
integer basis. -/
theorem writtenInteger_iff_of_basis
    (B : Basis (Fin n) ℤ (𝓞 F)) (hB : ∀ i, (B i : F) = θ i) (a : Fin n → ℚ) :
    θ.equivFun.symm a ∈ (1 : FractionalIdealOf F) ↔
      ∃ z : Fin n → ℤ, ∀ j, (z j : ℚ) = a j := by
  rw [← isIntegral_iff_mem_one]
  constructor
  · intro ha
    let x : 𝓞 F := ⟨θ.equivFun.symm a, ha⟩
    refine ⟨B.repr x, fun i => ?_⟩
    have exp := congrArg (fun z : 𝓞 F => (z : F)) (B.sum_repr x)
    have eq : θ.equivFun.symm (fun j => ((B.repr x j : ℤ) : ℚ)) = θ.equivFun.symm a := by
      rw [Basis.equivFun_symm_apply]
      simpa only [map_sum, map_zsmul, hB, Int.cast_smul_eq_zsmul ℚ, show (x : F) = θ.equivFun.symm a from rfl] using exp
    exact congrFun (θ.equivFun.symm.injective eq) i
  · rintro ⟨z, eq⟩
    rw [← funext eq, Basis.equivFun_symm_apply]
    apply IsIntegral.sum
    intro i _
    rw [Int.cast_smul_eq_zsmul ℚ, ← hB]
    exact (B i).2.zsmul _

private theorem integralPairing_iff_of_table
    (hT : IsMultiplicationTable θ T) (B : Basis (Fin n) ℤ (𝓞 F)) (hB : ∀ i, (B i : F) = θ i)
    (b : Fin n → Fin n → ℚ) (x : Fin n → ℚ) :
    x ∈ writtenPeriodIdealInverse T b ↔ ∀ j,
      θ.equivFun.symm x * θ.equivFun.symm (b j) ∈ (1 : FractionalIdealOf F) := by
  have coord (j : Fin n) : θ.equivFun.symm (periodIdealPairing T b x j) =
      θ.equivFun.symm x * θ.equivFun.symm (b j) := by
    change θ.equivFun.symm (periodProduct T (b j) x) = _
    rw [decode_periodProduct_of_table hT, mul_comm]
  simp only [← coord, writtenInteger_iff_of_basis B hB]
  constructor
  · rintro ⟨z,eq⟩ j
    refine ⟨fun k => z (finProdFinEquiv (j,k)), fun k => ?_⟩
    simpa only [periodIntegerEmbedding, LinearMap.coe_mk, AddHom.coe_mk, Nat.cast_one, div_one]
      using congrFun₂ eq j k
  · intro h
    choose c hc using h
    refine ⟨fun q => c (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2, ?_⟩
    funext j k
    simpa only [periodIntegerEmbedding, LinearMap.coe_mk, AddHom.coe_mk, Nat.cast_one, div_one,
      finProdFinEquiv.symm_apply_apply] using hc j k

set_option maxHeartbeats 1700000 in
theorem writtenPeriodIdealInverse_spec_of_table
    (hT : IsMultiplicationTable θ T) (B : Basis (Fin n) ℤ (𝓞 F)) (hB : ∀ i, (B i : F) = θ i)
    (b : Fin n → Fin n → ℚ) {I : FractionalIdealOf F} (nz : I ≠ 0)
    (basis : Submodule.span ℤ (Set.range fun j => θ.equivFun.symm (b j)) =
      (I : Submodule (𝓞 F) F).restrictScalars ℤ) :
    (writtenPeriodIdealInverse T b).map (θ.equivFun.symm.toLinearMap.restrictScalars ℤ) =
      ((I⁻¹ : FractionalIdealOf F) : Submodule (𝓞 F) F).restrictScalars ℤ := by
  ext y
  obtain ⟨x,rfl⟩ := θ.equivFun.symm.surjective y
  have X : θ.equivFun.symm x ∈ (writtenPeriodIdealInverse T b).map
      (θ.equivFun.symm.toLinearMap.restrictScalars ℤ) ↔ x ∈ writtenPeriodIdealInverse T b := by
    rw [Submodule.mem_map]
    exact ⟨fun ⟨z,h,e⟩ => θ.equivFun.symm.injective e ▸ h, fun h => ⟨x,h,rfl⟩⟩
  have pair : x ∈ writtenPeriodIdealInverse T b ↔ ∀ j,
      θ.equivFun.symm x * θ.equivFun.symm (b j) ∈ (1 : FractionalIdealOf F) :=
    integralPairing_iff_of_table hT B hB b x
  rw [X, pair]
  change _ ↔ θ.equivFun.symm x ∈ I⁻¹
  rw [FractionalIdeal.mem_inv_iff nz]
  constructor
  · intro h y hy
    have mem : y ∈ Submodule.span ℤ (Set.range fun j => θ.equivFun.symm (b j)) :=
      basis.ge hy
    clear hy
    induction mem using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨j,rfl⟩ := hw
      exact h j
    | zero => simp
    | add y z _ _ hy hz =>
      rw [mul_add]
      exact Submodule.add_mem (↑(1 : FractionalIdealOf F) : Submodule (𝓞 F) F) hy hz
    | smul c y _ hy =>
      rw [show θ.equivFun.symm x * (c • y) = c • (θ.equivFun.symm x * y) by
        simp [zsmul_eq_mul, mul_left_comm]]
      exact zsmul_mem (K := (↑(1 : FractionalIdealOf F) : Submodule (𝓞 F) F)) hy c
  · intro h j
    exact h _ (basis.le (Submodule.subset_span ⟨j,rfl⟩))

variable {δ : ℕ} {X : Submodule ℤ (Fin δ → Fin n → ℚ)}
    {Y : Submodule (𝓞 F) (Fin δ → F)}

/-- Solve a prefix pivot for the supplied coordinates of the field unit. -/
noncomputable def tablePrefixVector {n δ : ℕ} (T : Fin n → Fin n → Fin n → ℚ) (one : Fin n → ℚ)
    (X : Submodule ℤ (Fin δ → Fin n → ℚ)) (i : Fin δ) : Fin δ → Fin n → ℚ :=
  zSolve (periodPrefixMultiple T X i) (LinearMap.proj i) one

noncomputable def primePowerPrefixVector {n δ : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (X : Submodule ℤ (Fin δ → Fin n → ℚ)) (i : Fin δ) : Fin δ → Fin n → ℚ :=
  tablePrefixVector T (fun k => (primePowerUnitRow T k : ℚ)) X i

set_option maxHeartbeats 2200000 in
theorem periodPrefixMultiple_map_of_table
    (hT : IsMultiplicationTable θ T) (B : Basis (Fin n) ℤ (𝓞 F)) (hB : ∀ i, (B i : F) = θ i)
    (hx : X.map (periodReadTableau θ (Equiv.refl (Fin δ))) = Y.restrictScalars ℤ)
    (fgX : X.FG) (fgY : Y.FG) (i : Fin δ) (nz : periodPrefixIdeal Y i ≠ 0) :
    (periodPrefixMultiple T X i).map (periodReadTableau θ (Equiv.refl (Fin δ))) =
      (((↑((periodPrefixIdeal Y i)⁻¹) : Submodule (𝓞 F) F) •
        periodPrefix Y (i.val+1)) : Submodule (𝓞 F) (Fin δ → F)).restrictScalars ℤ := by
  let W := periodPrefix X (i.val+1)
  let J := writtenPeriodIdealInverse T (periodPrefixIdealRows X i)
  let read := periodReadTableau θ (Equiv.refl (Fin δ))
  let a := rankBasis n J
  let v := zgen W
  let readF := θ.equivFun.symm.toLinearMap.restrictScalars ℤ
  have fgW : W.FG := fgX.of_le inf_le_left
  have idJ : J.map readF = (↑((periodPrefixIdeal Y i)⁻¹) : Submodule (𝓞 F) F).restrictScalars ℤ :=
    writtenPeriodIdealInverse_spec_of_table hT B hB _ nz (periodPrefixIdealRows_span θ hx fgX fgY i)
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
  exact decode_periodProduct_of_table hT _ _

set_option maxHeartbeats 2200000 in
/-- The written forward solves give a pseudo-basis with the projected
fractional ideals and the decoded written frame. -/
theorem tablePrefixVector_isPseudoBasis
    (hT : IsMultiplicationTable θ T) (B : Basis (Fin n) ℤ (𝓞 F)) (hB : ∀ i, (B i : F) = θ i)
    (one : Fin n → ℚ) (unit : θ.equivFun.symm one = 1)
    (hx : X.map (periodReadTableau θ (Equiv.refl (Fin δ))) = Y.restrictScalars ℤ)
    (fgX : X.FG) (fgY : Y.FG) (nz : ∀ i, periodPrefixIdeal Y i ≠ 0) :
    IsPseudoBasis Y (periodPrefixIdeal Y) (fun i =>
      periodReadTableau θ (Equiv.refl (Fin δ)) (tablePrefixVector T one X i)) := by
  let read := periodReadTableau θ (Equiv.refl (Fin δ))
  have identification (i : Fin δ) := periodPrefixMultiple_map_of_table hT B hB hx fgX fgY i (nz i)
  have fg (i : Fin δ) : (periodPrefixMultiple T X i).FG :=
    Submodule.fg_span (Set.finite_range _)
  apply periodPrefix_isPseudoBasis fgY nz
  · intro i
    have mem : read (tablePrefixVector T one X i) ∈ (periodPrefixMultiple T X i).map read :=
      Submodule.mem_map_of_mem (zSolve_mem (fg i) _ _)
    exact (identification i).le mem
  · intro i
    let proj : (Fin δ → Fin n → ℚ) →ₗ[ℤ] (Fin n → ℚ) := LinearMap.proj i
    obtain ⟨v, hv, eq⟩ := Submodule.mem_map.1 (periodPrefixInverse_one fgY (nz i))
    obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.1 ((identification i).ge hv)
    have pivot : proj w = one := by
      apply θ.equivFun.symm.injective
      change θ.equivFun.symm (w i) = _
      rw [unit]
      exact eq
    have solved := map_zSolve (fg i) (show one ∈
      (periodPrefixMultiple T X i).map proj from ⟨w,hw,pivot⟩)
    change θ.equivFun.symm (proj (zSolve (periodPrefixMultiple T X i) proj one)) = 1
    rw [solved, unit]

theorem primePowerPrefixVector_isPseudoBasis
    (hT : IsMultiplicationTable θ T) (B : Basis (Fin n) ℤ (𝓞 F)) (hB : ∀ i, (B i : F) = θ i)
    (unit : θ.equivFun.symm (fun k => (primePowerUnitRow T k : ℚ)) = 1)
    (hx : X.map (periodReadTableau θ (Equiv.refl (Fin δ))) = Y.restrictScalars ℤ)
    (fgX : X.FG) (fgY : Y.FG) (nz : ∀ i, periodPrefixIdeal Y i ≠ 0) :
    IsPseudoBasis Y (periodPrefixIdeal Y) (fun i =>
      periodReadTableau θ (Equiv.refl (Fin δ)) (primePowerPrefixVector T X i)) :=
  tablePrefixVector_isPseudoBasis hT B hB _ unit hx fgX fgY nz

set_option maxHeartbeats 1600000 in
private theorem writtenCanonicalIdeal_rows_of_basis (R : Matrix (Fin n) (Fin n) ℚ)
    {I : FractionalIdealOf F} (nz : I ≠ 0)
    (span : Submodule.span ℤ (Set.range fun j => θ.equivFun.symm (R j)) = NumberFields.grp I) :
    let H := (periodCanonicalIdeal R).2
    IsHNF H ∧
      Submodule.span ℤ (Set.range fun j => periodReadIdealRow θ R.den (H j)) = NumberFields.grp I := by
  intro H
  let read := periodReadIdealRow θ R.den
  have inj : Function.Injective read := by
    intro x y eq
    have e := θ.equivFun.symm.injective eq
    have d : (R.den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 R.den_ne_zero
    funext j
    have eq' : (x j : ℚ) / R.den = (y j : ℚ) / R.den := congrFun e j
    rw [div_eq_mul_inv, div_eq_mul_inv] at eq'
    exact_mod_cast mul_right_cancel₀ (inv_ne_zero d) eq' 
  have rows : (rowSpan R.num).map read = NumberFields.grp I := by
    rw [rowSpan, Submodule.map_span, ← Set.range_comp, ← span]
    apply congrArg (Submodule.span ℤ)
    apply congrArg Set.range
    funext j
    exact congrArg θ.equivFun.symm (funext (R.num_div_den j))
  have rank : finrank ℤ (rowSpan R.num) = n := calc
    finrank ℤ (rowSpan R.num) = finrank ℤ ((rowSpan R.num).map read) :=
      (Submodule.equivMapOfInjective read inj _).finrank_eq
    _ = finrank ℤ (NumberFields.grp I) := by rw [rows]
    _ = n := (zrk_ideal nz).trans (by simpa using finrank_eq_card_basis θ)
  obtain ⟨normal, explained⟩ := hnfBasis_spec rank
  refine ⟨normal,?_⟩
  have eq := congrArg (Submodule.map read) explained
  change (rowSpan H).map read = (rowSpan R.num).map read at eq
  rw [rowSpan, Submodule.map_span, ← Set.range_comp] at eq
  exact eq.trans rows

set_option maxHeartbeats 1800000 in
theorem writtenCanonicalIdeal_spec_of_basis
    (B : Basis (Fin n) ℤ (𝓞 F)) (hB : ∀ i, (B i : F) = θ i) (R : Matrix (Fin n) (Fin n) ℚ)
    {I : FractionalIdealOf F} (nz : I ≠ 0)
    (span : Submodule.span ℤ (Set.range fun j => θ.equivFun.symm (R j)) = NumberFields.grp I) :
    let C := periodCanonicalIdeal R
    let v (j : Fin n) := θ.equivFun.symm fun k => ((C.2 j k : ℤ) : ℚ) / C.1
    (IsHNF C.2 ∧ IsLeast {d : ℕ | 1 ≤ d ∧ ∀ j, IsIntegral ℤ (d * v j)} C.1) ∧
      Submodule.span ℤ (Set.range v) = NumberFields.grp I := by
  intro C v
  have h := writtenCanonicalIdeal_rows_of_basis (θ := θ) R nz span
  have vs : Submodule.span ℤ (Set.range v) = NumberFields.grp I := h.2
  have integral (d : ℕ) (x : Fin n → ℚ) :
      IsIntegral ℤ (d * θ.equivFun.symm x) ↔ ∀ j, ∃ z : ℤ, (d : ℚ) * x j = z := by
    rw [show (d : F) * θ.equivFun.symm x = θ.equivFun.symm ((d : ℚ) • x) by
      rw [map_smul, Algebra.smul_def, map_natCast]]
    rw [isIntegral_iff_mem_one, writtenInteger_iff_of_basis B hB]
    constructor
    · rintro ⟨z, hz⟩ j
      exact ⟨z j, (hz j).symm⟩
    · intro h
      choose z hz using h
      exact ⟨z, fun j => (hz j).symm⟩
  have integralSpan (f : Fin n → F) (d : ℕ) :
      (∀ y ∈ Submodule.span ℤ (Set.range f), IsIntegral ℤ (d * y)) ↔
        ∀ j, IsIntegral ℤ (d * f j) := by
    refine ⟨fun all j => all _ (Submodule.subset_span ⟨j,rfl⟩), fun all y hy => ?_⟩
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 hy
    rw [Finset.mul_sum]
    exact .sum _ fun j _ => by rw [mul_smul_comm]; exact (all j).zsmul _
  have same (d : ℕ) : (∀ j, IsIntegral ℤ (d * v j)) ↔ R.den ∣ d := by
    rw [← integralSpan v, vs, ← span, integralSpan]
    exact (forall_congr' fun j => integral d (R j)).trans (R.den_dvd_iff_int).symm
  exact ⟨⟨h.1, ⟨⟨Nat.one_le_iff_ne_zero.2 R.den_ne_zero, (same _).2 dvd_rfl⟩,
    fun d hd => Nat.le_of_dvd hd.1 ((same d).1 hd.2)⟩⟩, vs⟩

set_option maxHeartbeats 900000 in
theorem tablePrefixVector_poly {Γ : Ctx} {n δ : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {one : ∀ i, Fin (n i) → ℚ} {X : ∀ i, Submodule ℤ (Fin (δ i) → Fin (n i) → ℚ)} {j : ∀ i, Fin (δ i)}
    (hn : PolyU Γ n) (hδ : PolyU Γ δ) (hT : Poly Γ T) (hOne : Poly Γ one) (hj : Poly Γ j) (hX : Poly Γ X)
    (fg : ∀ i, (X i).FG)
    (inj : ∀ i, Function.Injective (periodIdealPairing (T i) (periodPrefixIdealRows (X i) (j i)))) :
    Poly Γ fun i => tablePrefixVector (T i) (one i) (X i) (j i) := by
  let en := PolyEnum.fin hn
  let ed := PolyEnum.fin hδ
  have zero : Poly Γ fun i => (0 : Fin (n i) → ℚ) := Poly.fun_const en (Poly.const 0)
  have zz : Poly Γ fun i => (0 : Fin (δ i) → Fin (n i) → ℚ) := Poly.fun_const ed zero
  have hM : Poly Γ fun i => periodPrefixMultiple (T i) (X i) (j i) :=
    periodPrefixMultiple_poly (T := T) (X := X) (j := j) hn hδ hT hj hX fg inj
  let E := Γ.all fun i => Fin (δ i) → Fin (n i) → ℚ
  have point : Poly E fun u => u.2.1 := Poly.var
  have coord : Poly E fun u => u.2.1 (j u.1) := point.app hj.weaken
  let M i := periodPrefixMultiple (T i) (X i) (j i)
  let proj (i : Γ.ι) : (Fin (δ i) → Fin (n i) → ℚ) →ₗ[ℤ] (Fin (n i) → ℚ) := LinearMap.proj (j i)
  exact Poly.zSolve (Γ := Γ) (M := fun i => Fin (δ i) → Fin (n i) → ℚ)
    (M' := fun i => Fin (n i) → ℚ) (X := M) (f := proj) (b := one) hM coord hOne zz zero

theorem primePowerPrefixVector_poly {Γ : Ctx} {n δ : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {X : ∀ i, Submodule ℤ (Fin (δ i) → Fin (n i) → ℚ)} {j : ∀ i, Fin (δ i)}
    (hn : PolyU Γ n) (hδ : PolyU Γ δ) (hT : Poly Γ T) (hj : Poly Γ j) (hX : Poly Γ X)
    (fg : ∀ i, (X i).FG)
    (inj : ∀ i, Function.Injective (periodIdealPairing (T i) (periodPrefixIdealRows (X i) (j i)))) :
    Poly Γ fun i => primePowerPrefixVector (T i) (X i) (j i) := by
  have hOne : Poly Γ fun i k => (primePowerUnitRow (T i) k : ℚ) := by
    apply Poly.lam (PolyEnum.fin hn)
    exact ((primePowerUnitRow_poly hn hT).weaken.app Poly.var).rat_intCast
  exact tablePrefixVector_poly hn hδ hT hOne hj hX fg inj

end PrimeFiltration
