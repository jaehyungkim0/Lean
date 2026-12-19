import PrimeFiltration.SmoothTotientPlaceLabels
import PrimeFiltration.PrimePowerDualValues

namespace PrimeFiltration

open QL NumberField Matrix Module OneField

/-- Real embedding matrix in increasing order of the least unit representatives. -/
noncomputable def smoothPlaceValues {m n d : ℕ} [NeZero m] (t : ℕ)
    (B : Matrix (Fin n) (Fin d) ℚ) : Matrix (Fin d) (Fin d) ℚ :=
  let labels := (smoothPlaceLabels (m := m) B).sort (· ≤ ·)
  of fun i j => powerCosineEval m (t + powerCosineExtra (B.col j)) (labels.getD i.val 0) (B.col j)

theorem smoothPlaceValues_poly {Γ : Ctx} {m n d t : Γ.ι → ℕ} [∀ i, NeZero (m i)]
    {B : ∀ i, Matrix (Fin (n i)) (Fin (d i)) ℚ}
    (hm : PolyU Γ m) (hn : PolyU Γ n) (hd : PolyU Γ d) (ht : PolyU Γ t) (hB : Poly Γ B) :
    Poly Γ fun i => smoothPlaceValues (m := m i) (t i) (B i) := by
  have ord : Poly (Γ.all fun _ => ℕ × ℕ) fun z => z.2.1.1 ≤ z.2.1.2 := Poly.var.fst.nat_le Poly.var.snd
  let labels := (smoothPlaceLabels_poly hm hn hd hB).finset_sort (r := fun _ a b => a ≤ b) ord
  let en := PolyEnum.fin hn
  let ed := PolyEnum.fin hd
  apply Poly.lam ed
  apply Poly.lam ed.weaken
  let Δ := (Γ.all fun i => Fin (d i)).all fun i => Fin (d i.1)
  have col : Poly Δ fun z => (B z.1.1).col z.2.1 :=
    Poly.lam en.weaken.weaken ((hB.weaken.weaken.weaken.app Poly.var).app Poly.var.weaken)
  apply powerCosineEval_poly hm.toPoly.weaken.weaken (ht.weaken.weaken.un_add (powerCosineExtra_poly col)) _ col
  exact labels.weaken.weaken.list_getD Poly.var.weaken.fin_val (QL.Poly.const 0)

theorem smoothPlaceValues_error {m d : ℕ} [NeZero m] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {m} ℚ K] {ζ : K} (root : IsPrimitiveRoot ζ m)
    (F : IntermediateField ℚ K) [IsTotallyReal F] (c : Basis (Fin d) ℚ F)
    (B : Matrix (Fin (root.powerBasis ℚ).dim) (Fin d) ℚ)
    (cols : ∀ j, B.col j = (root.powerBasis ℚ).basis.equivFun (c j : K)) :
    ∃ places : Fin d ≃ Place F, ∀ t i j,
      |(smoothPlaceValues (m := m) t B i j : ℝ) - places i (c j)| ≤ (2⁻¹ : ℝ)^t := by
  obtain ⟨places,h⟩ := smoothPlaceLabels_equiv root F c B cols
  let S := smoothPlaceLabels (m := m) B
  have count : S.card = d := by
    rw [← Fintype.card_coe, Fintype.card_congr places, card_place]
    simpa using finrank_eq_card_basis c
  let order := S.orderIsoOfFin count
  refine ⟨order.toEquiv.trans places, fun t i j => ?_⟩
  obtain ⟨σ,extF,phase⟩ := h (order i)
  have label : (S.sort (· ≤ ·)).getD i.val 0 = (order i).val := by
    rw [Finset.coe_orderIsoOfFin_apply, Finset.orderEmbOfFin_apply]
    exact List.getD_eq_getElem _ _ _
  change |(powerCosineEval m (t + powerCosineExtra (B.col j)) _ _ : ℝ) - places (order i) (c j)| ≤ _
  rw [label,cols]
  let x := (root.powerBasis ℚ).basis.equivFun (c j : K)
  apply (powerCosineEval_error root (places (order i)) _ σ extF phase (c j) _).trans
  have bound := Rat.cast_le (K := ℝ).mpr (le_two_pow_ceilLog (∑ q, |x q|))
  push_cast at bound
  change (∑ q, |(x q : ℝ)|) * (2⁻¹ : ℝ)^(t + powerCosineExtra x) ≤ _
  calc
    _ ≤ (2 : ℝ)^(powerCosineExtra x) * (2⁻¹ : ℝ)^(t + powerCosineExtra x) :=
      mul_le_mul_of_nonneg_right bound (by positivity)
    _ = _ := by rw [pow_add, ← mul_left_comm, ← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow, mul_one]

/-- Requested absolute precision for the trace dual, with the same place order as the primal basis. -/
noncomputable def smoothDualValues {m n d : ℕ} [NeZero m] (t : ℕ)
    (B : Matrix (Fin n) (Fin d) ℚ) (T : Fin d → Fin d → Fin d → ℚ) :=
  primePowerDualValues T (smoothPlaceValues (m := m) (t + primePowerDualExtra 1 T) B)

theorem smoothDualValues_poly {Γ : Ctx} {m n d t : Γ.ι → ℕ} [∀ i, NeZero (m i)]
    {B : ∀ i, Matrix (Fin (n i)) (Fin (d i)) ℚ} {T : ∀ i, Fin (d i) → Fin (d i) → Fin (d i) → ℚ}
    (hm : PolyU Γ m) (hn : PolyU Γ n) (hd : PolyU Γ d) (ht : PolyU Γ t) (hB : Poly Γ B) (hT : Poly Γ T) :
    Poly Γ fun i => smoothDualValues (m := m i) (t i) (B i) (T i) :=
  primePowerDualValues_poly hd hT (smoothPlaceValues_poly hm hn hd
    (ht.un_add (primePowerDualExtra_poly (QL.Poly.const 1) hd hT)) hB)

theorem smoothDualValues_error {m d : ℕ} [NeZero m] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {m} ℚ K] {ζ : K} (root : IsPrimitiveRoot ζ m)
    (F : IntermediateField ℚ K) [IsTotallyReal F] (c : Basis (Fin d) ℚ F)
    (B : Matrix (Fin (root.powerBasis ℚ).dim) (Fin d) ℚ)
    (cols : ∀ j, B.col j = (root.powerBasis ℚ).basis.equivFun (c j : K))
    {T : Fin d → Fin d → Fin d → ℚ} (hT : IsMultiplicationTable c T) :
    ∃ places : Fin d ≃ Place F, (∀ t i j,
      |(smoothPlaceValues (m := m) t B i j : ℝ) - places i (c j)| ≤ (2⁻¹ : ℝ)^t) ∧
      ∀ t j w, |(smoothDualValues (m := m) t B T j w : ℝ) - places w (c.traceDual j)| ≤ (2⁻¹ : ℝ)^t := by
  obtain ⟨places,h⟩ := smoothPlaceValues_error root F c B cols
  refine ⟨places,h,fun t => primePowerDualValues_error hT 1 t places _ ?_⟩
  simpa only [Nat.cast_one,one_mul] using h (t + primePowerDualExtra 1 T)

end PrimeFiltration
