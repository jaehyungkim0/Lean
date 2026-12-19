import PrimeFiltration.PeriodPivotCorrect
import PrimeFiltration.EmbeddingPreparation
import PrimeFiltration.EmbeddingTrial
import PrimeFiltration.PeriodEmbeddingLabels

namespace PrimeFiltration.OneField
open QL QL.Descent Module NumberField Matrix Finset

abbrev PeriodFactor (n r : ℕ) := (Fin n → ℚ) × (Fin r → Fin n → ℚ)

/-- The exact factors computed from the original written matrix. -/
noncomputable def inputFactors {n r : ℕ} (p : ℕ) (cells : List (List ℕ))
    (B : Matrix (Fin r) (Fin r) (Fin n → ℚ)) : List (PeriodFactor n r) :=
  recomputedPeriodFactors (periodMultiplicationTable p (readPeriodCells n cells)) B (List.finRange r)

/-- Given the place table, use it to prepare the dual and factor tables for the signed trial. -/
noncomputable def projectionTables {n r : ℕ} (p k : ℕ) (cells : List (List ℕ))
    (values : Matrix (Fin n) (Fin n) ℚ) (factors : List (PeriodFactor n r)) :
    Matrix (Fin n) (Fin n) ℚ × (Fin factors.length → Fin r → Fin n → ℚ) :=
  (of fun j w => approximateDual p (readPeriodCells n cells j).card (values w j),
    fun l j w => preparePlaceFactor k (values w) (factors.get l).1 ((factors.get l).2 j))

/-- A signed trial from one written matrix, with explicit requested precisions
and mesh. The program reads only the prime, exponent cells, and matrix coefficients. -/
noncomputable def writtenPeriodTrial {n r : ℕ} (p t k Q s : ℕ) (cells : List (List ℕ))
    (B : Matrix (Fin r) (Fin r) (Fin n → ℚ)) :
    Σ L : ℕ, (Fin s → Fin L → Bool) → Fin s → Fin r → Fin n → ℚ :=
  let factors := inputFactors p cells B
  let tables := projectionTables p k cells (writePeriodValues p t n cells) factors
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

theorem writtenPeriodTrial_width {n r : ℕ} (p t k Q s : ℕ) (cells : List (List ℕ))
    (B : Matrix (Fin r) (Fin r) (Fin n → ℚ)) :
    (writtenPeriodTrial p t k Q s cells B).1 ≤ r := by
  simpa only [writtenPeriodTrial, inputFactors, recomputedPeriodFactors, List.length_ofFn,
    choosePeriodPivots, List.length_finRange, List.length_nil, Nat.zero_add] using
    fold_pivot_length (periodMultiplicationTable p (readPeriodCells n cells)) B (List.finRange r) []

theorem inputFactors_poly {Γ : Ctx} {p n r : Γ.ι → ℕ} {cells : Γ.ι → List (List ℕ)}
    {B : ∀ i, Matrix (Fin (r i)) (Fin (r i)) (Fin (n i) → ℚ)}
    (hp : Poly Γ p) (hn : PolyU Γ n) (hr : PolyU Γ r) (hc : Poly Γ cells) (hB : Poly Γ B) :
    Poly Γ fun i => inputFactors (p i) (cells i) (B i) := by
  have hRange : Poly Γ fun i => List.finRange (r i) :=
    (Poly.lam (PolyEnum.fin hr) Poly.var).ofFn_fun
  exact recomputedPeriodFactors_poly (PolyEnum.fin hn) (PolyEnum.fin hr)
    (periodMultiplicationTable_poly hp (readPeriodCells_poly hn hc)) hB hRange

/-- With prescribed unary precisions and batch count, the trial runs in
polynomial bit cost in the written input, binary mesh and supplied bits. -/
theorem writtenPeriodTrial_poly {Γ : Ctx} {p n r t k Q s : Γ.ι → ℕ}
    {cells : Γ.ι → List (List ℕ)}
    {B : ∀ i, Matrix (Fin (r i)) (Fin (r i)) (Fin (n i) → ℚ)}
    {bits : ∀ i, Fin (s i) → Fin (inputFactors (p i) (cells i) (B i)).length → Bool}
    (hp : Poly Γ p) (hn : PolyU Γ n) (hr : PolyU Γ r) (ht : PolyU Γ t) (hk : PolyU Γ k)
    (hQ : Poly Γ Q) (hs : PolyU Γ s) (hc : Poly Γ cells) (hB : Poly Γ B)
    (hbits : Poly Γ bits) :
    Poly Γ fun i => (writtenPeriodTrial (p i) (t i) (k i) (Q i) (s i) (cells i) (B i)).2
      (bits i) := by
  have fac := inputFactors_poly hp hn hr hc hB
  have values := writePeriodValues_poly hp ht hn hc
  have cs := readPeriodCells_poly hn hc
  have en := PolyEnum.fin hn
  have rEnum := PolyEnum.fin hr
  have lEnum := PolyEnum.fin fac.un_length
  have dual : Poly Γ fun i =>
      (projectionTables (p i) (k i) (cells i) (writePeriodValues (p i) (t i) (n i) (cells i)) (inputFactors (p i) (cells i) (B i))).1 := by
    apply Poly.lam en
    apply Poly.lam en.weaken
    simp only [projectionTables, Matrix.of_apply]
    let Δ := (Γ.all fun i => Fin (n i)).all fun u => Fin (n u.1)
    have j : Poly Δ fun u => u.1.2.1 := Poly.var.weaken
    have w : Poly Δ fun u => u.2.1 := Poly.var
    exact approximateDual_poly hp.weaken.weaken
      ((cs.weaken.weaken.app j).finset_card_nat) ((values.weaken.weaken.app w).app j)
  have factors : Poly Γ fun i =>
      (projectionTables (p i) (k i) (cells i) (writePeriodValues (p i) (t i) (n i) (cells i))
        (inputFactors (p i) (cells i) (B i))).2 := by
    apply Poly.lam lEnum
    apply Poly.lam rEnum.weaken
    apply Poly.lam en.weaken.weaken
    simp only [projectionTables]
    let Δ := ((Γ.all fun i => Fin (inputFactors (p i) (cells i) (B i)).length).all
      fun u => Fin (r u.1)).all fun u => Fin (n u.1.1)
    have l : Poly Δ fun u => u.1.1.2.1 := Poly.var.weaken.weaken
    have j : Poly Δ fun u => u.1.2.1 := Poly.var.weaken
    have w : Poly Δ fun u => u.2.1 := Poly.var
    have row := fac.weaken.weaken.weaken.list_get_apply l
    exact preparePlaceFactor_poly hk.weaken.weaken.weaken (values.weaken.weaken.weaken.app w)
      row.fst (row.snd.app j)
  exact writeEmbeddingTrial_poly en rEnum lEnum (PolyEnum.fin hs) hQ dual factors hbits

variable {p n r : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ F} {A : Fin n → Finset (ZMod p)}

/-- Every row index produced by the numerical program denotes an actual real
place, with exact covariance for the decoded factor list and a certified
uniform error for the computed dual table. -/
theorem writtenPeriodTrial_tables (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ F θ A)
    (size : ∀ i, (A i).card = finrank F K)
    (realField : ∀ w : F →+* ℂ, ∃ v : F →+* ℝ, w = Complex.ofRealHom.comp v)
    (v₀ : Place F) (B : Matrix (Fin r) (Fin r) (Fin n → ℚ))
    (psd : ∀ v : Place F, ((B.map θ.equivFun.symm).map v).PosSemidef) :
    let factors := inputFactors p (writeCells A) B
    ∃ places : Fin n ≃ Place F,
      (∀ w, ∑ l : Fin factors.length, sqf (fun j =>
        √(places w (θ.equivFun.symm (factors.get l).1)) *
          places w (θ.equivFun.symm ((factors.get l).2 j))) =
          (B.map θ.equivFun.symm).map (places w)) ∧
      (∀ t k j w, let vals := writePeriodValues p t n (writeCells A)
        let approx := projectionTables p k (writeCells A) vals factors
        |(approx.1 j w : ℝ) - places w (θ.traceDual j)| ≤ (2⁻¹ : ℝ)^t) ∧
      (∀ t k (l : Fin factors.length) j w,
        let vals := writePeriodValues p t n (writeCells A)
        let approx := projectionTables p k (writeCells A) vals factors
        let weight := (factors.get l).1
        let coeff := (factors.get l).2 j
        let v := places w
        let δ := (p : ℝ) * (2⁻¹ : ℝ)^t
        let e := √(δ * ∑ i, |(weight i : ℝ)|)
        let d := δ * ∑ i, |(coeff i : ℝ)|
        let M := |(evaluateAtApproximation (vals w) coeff : ℝ)|
        |(approx.2 l j w : ℝ) - √(v (θ.equivFun.symm weight)) * v (θ.equivFun.symm coeff)| ≤
          ((2⁻¹ : ℝ)^k + e) * M + √(v (θ.equivFun.symm weight)) * d) := by
  obtain ⟨places, approx⟩ := writePeriodValues_error hz pres realField
  have count (i : Fin n) : (A i).card ≤ p := (Finset.card_le_univ _).trans_eq (ZMod.card p)
  have symmetric : (B.map θ.equivFun.symm).IsSymm := by
    apply Matrix.ext
    intro i j
    apply v₀.injective
    simpa using (psd v₀).isHermitian.apply i j
  have factorEq : inputFactors p (writeCells A) B = (writtenDiagonalization
      (periodMultiplicationTable p (fun i => (A i).image ZMod.val)) B).2 := by
    unfold inputFactors
    rw [readPeriodCells_write]
    exact recomputedPeriodFactors_eq hz pres size B (List.finRange r) symmetric
  refine ⟨places, ?_, ?_, ?_⟩
  · intro w
    let factors := inputFactors p (writeCells A) B
    let convert (t : PeriodFactor n r) := sqf (fun j =>
      √(places w (θ.equivFun.symm t.1)) * places w (θ.equivFun.symm (t.2 j)))
    change (∑ l : Fin factors.length, convert (factors.get l)) = _
    rw [← List.sum_ofFn]
    refine (congrArg List.sum (List.ofFn_getElem_eq_map factors convert)).trans ?_
    rw [show factors = _ from factorEq]
    exact writtenDiagonalization_covariance hz pres size v₀ B psd (places w)
  · intro t k j w
    simp only [projectionTables, Matrix.of_apply, readPeriodCells_write,
      Finset.card_image_of_injective _ (ZMod.val_injective p)]
    have err := approximateDual_error hz pres size (places w) j _ (approx t w j)
    apply err.trans
    have hp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
    rw [div_le_iff₀ hp]
    exact mul_comm ((2⁻¹ : ℝ)^t) (p : ℝ) ▸
      mul_le_mul_of_nonneg_right (by exact_mod_cast count j) (by positivity)
  · intro t k l j w
    let factors := inputFactors p (writeCells A) B
    let weight := (factors.get l).1
    let coeff := (factors.get l).2 j
    let v := places w
    let δ := (p : ℝ) * (2⁻¹ : ℝ)^t
    let vals := writePeriodValues p t n (writeCells A)
    have pos : 0 ≤ v (θ.equivFun.symm weight) := by
      let ds := factors.map fun t => (θ.equivFun.symm t.1, fun j => θ.equivFun.symm (t.2 j))
      have hp : ∀ t ∈ ds, ∀ w : Place F, 0 < w t.1 := by
        dsimp only [ds]
        rw [show factors = _ from factorEq]
        exact (writtenDiagonalization_sound hz pres size v₀ B psd).2.2
      exact (hp _ (List.mem_map.mpr ⟨factors.get l, List.get_mem .., rfl⟩) v).le
    have err (i : Fin n) : |(vals w i : ℝ) - v (θ i)| ≤ δ :=
      (approx t w i).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast count i) (by positivity))
    exact preparePlaceFactor_error θ v k (vals w) weight coeff err pos (Real.sqrt_nonneg _)
      ((Real.sq_sqrt (by dsimp [δ]; positivity)).ge) le_rfl le_rfl

end PrimeFiltration.OneField
