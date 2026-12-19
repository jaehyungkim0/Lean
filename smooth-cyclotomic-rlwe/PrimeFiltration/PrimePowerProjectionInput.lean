import PrimeFiltration.PrimePowerPivot
import PrimeFiltration.PrimePowerDualValues
import PrimeFiltration.PrimePowerEmbeddingLabels
import PrimeFiltration.PrimePowerDiagonalization
import PrimeFiltration.PeriodProjectionInput

namespace PrimeFiltration

open QL QL.Descent Module NumberField Matrix Finset OneField

/-- The exact factors computed from the original written matrix. -/
noncomputable def primePowerInputFactors {n r : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (B : Matrix (Fin r) (Fin r) (Fin n → ℚ)) : List (PeriodFactor n r) :=
  primePowerRecomputedFactors T B (List.finRange r)

/-- Given the place table, use it to prepare the dual and factor tables for the signed trial. -/
noncomputable def primePowerProjectionTables {n r : ℕ} (k : ℕ) (T : Fin n → Fin n → Fin n → ℚ)
    (values dualValues : Matrix (Fin n) (Fin n) ℚ) (factors : List (PeriodFactor n r)) :
    Matrix (Fin n) (Fin n) ℚ × (Fin factors.length → Fin r → Fin n → ℚ) :=
  (primePowerDualValues T dualValues,
    fun l j w => preparePlaceFactor k (values w) (factors.get l).1 ((factors.get l).2 j))

/-- A signed trial from one written matrix, with explicit requested precisions
and mesh. The program reads only the prime, exponent cells, and matrix coefficients. -/
noncomputable def primePowerProjectionTrial {n r : ℕ} (m t k Q s : ℕ) (cells : List (List ℕ))
    (T : Fin n → Fin n → Fin n → ℚ)
    (B : Matrix (Fin r) (Fin r) (Fin n → ℚ)) :
    Σ L : ℕ, (Fin s → Fin L → Bool) → Fin s → Fin r → Fin n → ℚ :=
  let factors := primePowerInputFactors T B
  let tables := primePowerProjectionTables k T (primePowerPlaceValues m t n cells)
    (primePowerPlaceValues m (t + primePowerDualExtra m T) n cells) factors
  ⟨factors.length, writeEmbeddingTrial Q tables.1 tables.2⟩

private theorem fold_pivot_length {n r : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (B : Matrix (Fin r) (Fin r) (Fin n → ℚ)) (order selected : List (Fin r)) :
    (order.foldl (advancePeriodPivots T B) selected).length ≤ selected.length + order.length := by
  induction order generalizing selected with
  | nil => simp
  | cons j order ih =>
    rw [List.foldl_cons, List.length_cons]
    apply (ih _).trans
    unfold advancePeriodPivots
    split
    · omega
    · simp only [List.length_append, List.length_singleton]
      omega

theorem primePowerProjectionTrial_width {n r : ℕ} (m t k Q s : ℕ) (cells : List (List ℕ))
    (T : Fin n → Fin n → Fin n → ℚ)
    (B : Matrix (Fin r) (Fin r) (Fin n → ℚ)) :
    (primePowerProjectionTrial m t k Q s cells T B).1 ≤ r := by
  simpa only [primePowerProjectionTrial, primePowerInputFactors, primePowerRecomputedFactors, List.length_ofFn,
    choosePeriodPivots, List.length_finRange, List.length_nil, Nat.zero_add] using
    fold_pivot_length T B (List.finRange r) []

theorem primePowerInputFactors_poly {Γ : Ctx} {n r : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {B : ∀ i, Matrix (Fin (r i)) (Fin (r i)) (Fin (n i) → ℚ)}
    (hn : PolyU Γ n) (hr : PolyU Γ r) (hT : Poly Γ T) (hB : Poly Γ B) :
    Poly Γ fun i => primePowerInputFactors (T i) (B i) := by
  have hRange : Poly Γ fun i => List.finRange (r i) :=
    (Poly.lam (PolyEnum.fin hr) Poly.var).ofFn_fun
  exact primePowerRecomputedFactors_poly hn (PolyEnum.fin hr) hT hB hRange

/-- With prescribed unary precisions and batch count, the trial runs in
polynomial bit cost in the written input, binary mesh and supplied bits. -/
theorem primePowerProjectionTrial_poly {Γ : Ctx} {m n r t k Q s : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {cells : Γ.ι → List (List ℕ)}
    {B : ∀ i, Matrix (Fin (r i)) (Fin (r i)) (Fin (n i) → ℚ)}
    {bits : ∀ i, Fin (s i) → Fin (primePowerInputFactors (T i) (B i)).length → Bool}
    (hm : PolyU Γ m) (hn : PolyU Γ n) (hr : PolyU Γ r) (ht : PolyU Γ t) (hk : PolyU Γ k)
    (hQ : Poly Γ Q) (hs : PolyU Γ s) (hc : Poly Γ cells) (hT : Poly Γ T) (hB : Poly Γ B)
    (hbits : Poly Γ bits) :
    Poly Γ fun i => (primePowerProjectionTrial (m i) (t i) (k i) (Q i) (s i) (cells i) (T i) (B i)).2
      (bits i) := by
  have fac := primePowerInputFactors_poly hn hr hT hB
  have values := primePowerPlaceValues_poly hm ht hn hc
  have dualPrecision := ht.un_add (primePowerDualExtra_poly hm.toPoly hn hT)
  have dualValues := primePowerPlaceValues_poly hm dualPrecision hn hc
  have dual := primePowerDualValues_poly hn hT dualValues
  have en := PolyEnum.fin hn
  have rEnum := PolyEnum.fin hr
  have lEnum := PolyEnum.fin fac.un_length
  have factors : Poly Γ fun i =>
      (primePowerProjectionTables (k i) (T i) (primePowerPlaceValues (m i) (t i) (n i) (cells i))
        (primePowerPlaceValues (m i) (t i + primePowerDualExtra (m i) (T i)) (n i) (cells i))
        (primePowerInputFactors (T i) (B i))).2 := by
    apply Poly.lam lEnum
    apply Poly.lam rEnum.weaken
    apply Poly.lam en.weaken.weaken
    simp only [primePowerProjectionTables]
    let Δ := ((Γ.all fun i => Fin (primePowerInputFactors (T i) (B i)).length).all
      fun u => Fin (r u.1)).all fun u => Fin (n u.1.1)
    have l : Poly Δ fun u => u.1.1.2.1 := Poly.var.weaken.weaken
    have j : Poly Δ fun u => u.1.2.1 := Poly.var.weaken
    have w : Poly Δ fun u => u.2.1 := Poly.var
    have row := fac.weaken.weaken.weaken.list_get_apply l
    exact preparePlaceFactor_poly hk.weaken.weaken.weaken (values.weaken.weaken.weaken.app w)
      row.fst (row.snd.app j)
  exact writeEmbeddingTrial_poly en rEnum lEnum (PolyEnum.fin hs) hQ dual factors hbits

variable {p a n r : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p^(a+1)} ℚ K] {ζ : K} {F : IntermediateField ℚ K} [IsTotallyReal F]
    {θ : Basis (Fin n) ℚ F} {A : Fin n → Finset (ZMod (p^(a+1)))}
    {T : Fin n → Fin n → Fin n → ℚ}

/-- Every row index produced by the numerical program denotes an actual real
place, with exact covariance for the decoded factor list and a certified
uniform error for the computed dual table. -/
theorem primePowerProjectionTrial_tables (hz : IsPrimitiveRoot ζ (p^(a+1))) (odd : 2 < p)
    (pres : IsPrimePowerPeriodPresentation ζ F θ A)
    (hT : IsMultiplicationTable θ T)
    (hOne : θ.equivFun.symm (fun i => (primePowerUnitRow T i : ℚ)) = 1)
    (v₀ : Place F) (B : Matrix (Fin r) (Fin r) (Fin n → ℚ))
    (psd : ∀ v : Place F, ((B.map θ.equivFun.symm).map v).PosSemidef) :
    let m := p^(a+1)
    let factors := primePowerInputFactors T B
    ∃ places : Fin n ≃ Place F,
      (∀ w, ∑ l : Fin factors.length, sqf (fun j =>
        √(places w (θ.equivFun.symm (factors.get l).1)) *
          places w (θ.equivFun.symm ((factors.get l).2 j))) =
          (B.map θ.equivFun.symm).map (places w)) ∧
      (∀ t k j w, let vals := primePowerPlaceValues m t n (writeCells A)
        let approx := primePowerProjectionTables k T vals
          (primePowerPlaceValues m (t + primePowerDualExtra m T) n (writeCells A)) factors
        |(approx.1 j w : ℝ) - places w (θ.traceDual j)| ≤ (2⁻¹ : ℝ)^t) ∧
      (∀ t k (l : Fin factors.length) j w,
        let vals := primePowerPlaceValues m t n (writeCells A)
        let approx := primePowerProjectionTables k T vals
          (primePowerPlaceValues m (t + primePowerDualExtra m T) n (writeCells A)) factors
        let weight := (factors.get l).1
        let coeff := (factors.get l).2 j
        let v := places w
        let δ := (m : ℝ) * (2⁻¹ : ℝ)^t
        let e := √(δ * ∑ i, |(weight i : ℝ)|)
        let d := δ * ∑ i, |(coeff i : ℝ)|
        let M := |(evaluateAtApproximation (vals w) coeff : ℝ)|
        |(approx.2 l j w : ℝ) - √(v (θ.equivFun.symm weight)) * v (θ.equivFun.symm coeff)| ≤
          ((2⁻¹ : ℝ)^k + e) * M + √(v (θ.equivFun.symm weight)) * d) := by
  let m := p^(a+1)
  obtain ⟨places, approx⟩ := primePowerPlaceValues_error hz pres odd
  have count (i : Fin n) : (A i).card ≤ m := (Finset.card_le_univ _).trans_eq (ZMod.card m)
  have symmetric : (B.map θ.equivFun.symm).IsSymm := by
    apply Matrix.ext
    intro i j
    apply v₀.injective
    simpa using (psd v₀).isHermitian.apply i j
  have factorEq : primePowerInputFactors T B =
      (eliminateSymmetric (periodProduct T) (primePowerInverse T) B (List.finRange r)).2 :=
    primePowerRecomputedFactors_eq hT hOne B (List.finRange r) symmetric
  refine ⟨places, ?_, ?_, ?_⟩
  · intro w
    let factors := primePowerInputFactors T B
    let convert (t : PeriodFactor n r) := sqf (fun j =>
      √(places w (θ.equivFun.symm t.1)) * places w (θ.equivFun.symm (t.2 j)))
    change (∑ l : Fin factors.length, convert (factors.get l)) = _
    rw [← List.sum_ofFn]
    refine (congrArg List.sum (List.ofFn_getElem_eq_map factors convert)).trans ?_
    rw [show factors = _ from factorEq]
    exact primePowerDiagonalization_covariance hT hOne v₀ B psd (places w)
  · intro t k j w
    apply primePowerDualValues_error hT m t places _ _ j w
    intro w i
    exact (approx _ w i).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast count i) (by positivity))
  · intro t k l j w
    let factors := primePowerInputFactors T B
    let weight := (factors.get l).1
    let coeff := (factors.get l).2 j
    let v := places w
    let δ := (m : ℝ) * (2⁻¹ : ℝ)^t
    let vals := primePowerPlaceValues m t n (writeCells A)
    have pos : 0 ≤ v (θ.equivFun.symm weight) := by
      let ds := factors.map fun t => (θ.equivFun.symm t.1, fun j => θ.equivFun.symm (t.2 j))
      have hp : ∀ t ∈ ds, ∀ w : Place F, 0 < w t.1 := by
        dsimp only [ds]
        rw [show factors = _ from factorEq]
        exact (primePowerDiagonalization_sound hT hOne v₀ B psd).2.2
      exact (hp _ (List.mem_map.mpr ⟨factors.get l, List.get_mem .., rfl⟩) v).le
    have err (i : Fin n) : |(vals w i : ℝ) - v (θ i)| ≤ δ :=
      (approx t w i).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast count i) (by positivity))
    exact preparePlaceFactor_error θ v k (vals w) weight coeff err pos (Real.sqrt_nonneg _)
      ((Real.sq_sqrt (by dsimp [δ]; positivity)).ge) le_rfl le_rfl

end PrimeFiltration
