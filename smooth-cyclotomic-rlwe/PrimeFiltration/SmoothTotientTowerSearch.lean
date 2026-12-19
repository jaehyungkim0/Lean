import PrimeFiltration.SmoothTotientFixedTable
import PrimeFiltration.PeriodTowerStep
import PrimeFiltration.SmoothTotientTower

namespace PrimeFiltration

open QL Module NumberField OneField Matrix

theorem fixedIntegerRows_length {m : ℕ} [NeZero m] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {m} ℚ K] {ζ : K} (root : IsPrimitiveRoot ζ m) (gs : List (ZMod m)ˣ) :
    (fixedIntegerRows m (root.powerBasis ℚ).dim (gs.map fun g => g.val.val)).length =
      finrank ℚ (cyclotomicFixedField K gs) := by
  obtain ⟨B, _⟩ := fixedIntegerRows_basis root gs
  simpa only [Fintype.card_fin] using (finrank_eq_card_basis
    (B.localizationLocalization ℚ (nonZeroDivisors ℤ) (cyclotomicFixedField K gs))).symm

/-- A single new unit exponent cuts the degree by its smallest prime divisor. -/
theorem exists_fixedField_cons_step {m : ℕ} [NeZero m] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {m} ℚ K] {ζ : K} (root : IsPrimitiveRoot ζ m)
    (gs : List (ZMod m)ˣ) (high : 1 < finrank ℚ (cyclotomicFixedField K gs)) :
    ∃ g : (ZMod m)ˣ, finrank ℚ (cyclotomicFixedField K (g::gs)) =
      periodTowerNextDegree (finrank ℚ (cyclotomicFixedField K gs)) := by
  let := IsCyclotomicExtension.isAbelianGalois {m} ℚ K
  let F := cyclotomicFixedField K gs
  let n := finrank ℚ F
  let p := n.minFac
  let : Fact p.Prime := ⟨Nat.minFac_prime (by change 1 < n at high; omega)⟩
  obtain ⟨τ, ord⟩ := exists_prime_orderOf_dvd_card' (G := F ≃ₐ[ℚ] F) p
    (by rw [IsGalois.card_aut_eq_finrank]; exact Nat.minFac_dvd _)
  let σ := τ.liftNormal K
  have hσ : σ.restrictNormal F = τ := τ.restrict_liftNormal K
  let e := IsCyclotomicExtension.Rat.galEquivZMod m K
  let D := IntermediateField.fixedField (Subgroup.zpowers τ)
  have step : finrank D F = p := by
    dsimp only [D]
    rw [IntermediateField.finrank_fixedField_eq_card, Nat.card_zpowers, ord]
  have memD (x : F) : x ∈ D ↔ τ x = x := by
    dsimp only [D]
    rw [IntermediateField.mem_fixedField_iff]
    exact ⟨fun h => h τ (Subgroup.mem_zpowers τ), fun h t ht =>
      (Subgroup.zpowers_le_of_mem (H := MulAction.stabilizer (F ≃ₐ[ℚ] F) x) h) ht⟩
  have cons (x : K) : x ∈ cyclotomicFixedField K (e σ :: gs) ↔ σ x = x ∧ x ∈ F := by
    have one := mem_fixedField_iff_ambientAction root (e σ :: gs) x
    have rest := mem_fixedField_iff_ambientAction root gs x
    dsimp only at one rest
    rw [one, List.forall_mem_cons, show x ∈ F ↔ _ from rest, ambientAction_correct root σ]
    let b := (root.powerBasis ℚ).basis
    have ev : LinearMap.toMatrix b b σ.toLinearMap *ᵥ b.equivFun x = b.equivFun (σ x) :=
      σ.toLinearMap.toMatrix_mulVec_repr b b x
    rw [ev, b.equivFun.injective.eq_iff]
  have eq : cyclotomicFixedField K (e σ :: gs) = D.map F.val := by
    ext x
    rw [cons]
    constructor
    · rintro ⟨hx, hxF⟩
      let y : F := ⟨x, hxF⟩
      refine ⟨y, (memD y).mpr (Subtype.ext ?_), rfl⟩
      change (τ y : K) = x
      rw [← hσ]
      exact (σ.restrictNormal_apply F y).trans hx
    · rintro ⟨y, hy, rfl⟩
      refine ⟨?_, y.property⟩
      exact (σ.restrictNormal_apply F y).symm.trans
        (congrArg Subtype.val ((show σ.restrictNormal F = τ from hσ) ▸ (memD y).mp hy))
  refine ⟨e σ, ?_⟩
  rw [eq, ← (D.equivMap F.val).toLinearEquiv.finrank_eq]
  have deg := finrank_mul_finrank ℚ D F
  rw [step] at deg
  change finrank ℚ D = n / p
  rw [← show finrank ℚ D * p = n from deg, Nat.mul_div_cancel _ (Fact.out : p.Prime).pos]

/-- Test unit exponents in order and retain the first one yielding the required degree. -/
noncomputable def fixedTowerNext (m n : ℕ) [NeZero m] (gs : List ℕ) : Option ℕ :=
  let target := periodTowerNextDegree (fixedIntegerRows m n gs).length
  if 1 < (fixedIntegerRows m n gs).length then
    (List.range m).find? fun g => decide (g.Coprime m ∧ (fixedIntegerRows m n (g::gs)).length = target)
  else none

theorem fixedTowerNext_poly {Γ : Ctx} {m n : Γ.ι → ℕ} [∀ i, NeZero (m i)] {gs : Γ.ι → List ℕ}
    (hm : PolyU Γ m) (hn : PolyU Γ n) (hg : Poly Γ gs) :
    Poly Γ fun i => fixedTowerNext (m i) (n i) (gs i) := by
  have target := periodTowerNextDegree_poly (fixedIntegerRows_poly hm hn hg).un_length
  refine Poly.ite' ((QL.Poly.const 1).nat_lt (fixedIntegerRows_poly hm hn hg).un_length.toPoly) ?_ Poly.none
  apply (Poly.list_range hm).list_find?
  exact ((Poly.var.nat_coprime hm.toPoly.weaken).and' (((fixedIntegerRows_poly hm.weaken hn.weaken
    (Poly.var.cons hg.weaken)).un_length.toPoly).eq target.toPoly.weaken)).decide

theorem fixedTowerNext_spec {m : ℕ} [NeZero m] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {m} ℚ K] {ζ : K} (root : IsPrimitiveRoot ζ m) (gs : List (ZMod m)ˣ)
    (high : 1 < finrank ℚ (cyclotomicFixedField K gs)) :
    ∃ g : (ZMod m)ˣ, fixedTowerNext m (root.powerBasis ℚ).dim (gs.map fun u => u.val.val) =
        some g.val.val ∧ finrank ℚ (cyclotomicFixedField K (g::gs)) =
          periodTowerNextDegree (finrank ℚ (cyclotomicFixedField K gs)) := by
  obtain ⟨g, h⟩ := exists_fixedField_cons_step root gs high
  let n := (root.powerBasis ℚ).dim
  let exps := gs.map fun u : (ZMod m)ˣ => u.val.val
  let target := periodTowerNextDegree (fixedIntegerRows m n exps).length
  let test (k : ℕ) := decide (k.Coprime m ∧ (fixedIntegerRows m n (k::exps)).length = target)
  have valid (u : (ZMod m)ˣ) : test u.val.val = true ↔
      finrank ℚ (cyclotomicFixedField K (u::gs)) = periodTowerNextDegree (finrank ℚ (cyclotomicFixedField K gs)) := by
    have eq := fixedIntegerRows_length root (u::gs)
    simp only [List.map_cons] at eq
    simp [test, target, exps, n, eq, fixedIntegerRows_length root gs]
    exact fun _ => (ZMod.unitsEquivCoprime u).property
  have found : ((List.range m).find? test).isSome := List.find?_isSome.mpr
    ⟨g.val.val, List.mem_range.mpr g.val.val_lt, (valid g).mpr h⟩
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp found
  have lt := List.mem_range.mp (List.mem_of_find?_eq_some ha)
  have ok := List.find?_some ha
  have cop := (of_decide_eq_true ok).1
  let u := (ZMod.unitsEquivCoprime (n := m)).symm ⟨(a : ZMod m), by simpa [ZMod.val_natCast, Nat.mod_eq_of_lt lt] using cop⟩
  have val : u.val.val = a := by
    have eq := congrArg Subtype.val (ZMod.unitsEquivCoprime.apply_symm_apply
      (⟨(a : ZMod m), by simpa [ZMod.val_natCast, Nat.mod_eq_of_lt lt] using cop⟩ : {x : ZMod m // x.val.Coprime m}))
    exact (congrArg ZMod.val eq).trans (by simp [ZMod.val_natCast, Nat.mod_eq_of_lt lt])
  refine ⟨u, ?_, (valid u).mp (val ▸ ok)⟩
  unfold fixedTowerNext
  have highWritten : 1 < (fixedIntegerRows m n exps).length := (fixedIntegerRows_length root gs).symm ▸ high
  split
  · exact val ▸ ha
  · rename_i bad; exact (bad highWritten).elim

end PrimeFiltration
