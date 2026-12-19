import PrimeFiltration.PrimePowerFrameInverse
import PrimeFiltration.PrimePowerTowerLine
import PrimeFiltration.PeriodPivotCorrect

namespace PrimeFiltration

open QL Module NumberField Matrix OneField

section
variable {n r k : ℕ} {F : Type} [Field F] [NumberField F]
  {θ : Basis (Fin n) ℚ F} {T : Fin n → Fin n → Fin n → ℚ}

/-- The decoded residual is the Schur expression over the original field.
All rational arithmetic is applied directly to the original written matrix. -/
theorem primePowerSchur_eq (hT : IsMultiplicationTable θ T)
    (B : Matrix (Fin r) (Fin r) (Fin n → ℚ)) (P : Fin k → Fin r)
    (unit : IsUnit ((B.map θ.equivFun.symm).submatrix P P).det) :
    let D := B.map θ.equivFun.symm
    (periodSchur T B P).map θ.equivFun.symm =
      D - D.submatrix id P * (D.submatrix P P)⁻¹ * D.submatrix P id := by
  let D := B.map θ.equivFun.symm
  let read := θ.equivFun.symm
  apply Matrix.ext
  intro i j
  let y : Fin k × Fin n → ℚ := fun a => B (P a.1) j a.2
  let z := periodSolve T (B.submatrix P P) y
  have solve := primePowerSolve_eq hT (B.submatrix P P) y unit
  change readPeriodVector θ z = (D.submatrix P P)⁻¹ *ᵥ (D.submatrix P id).col j at solve
  have mul := periodBlockMatrix_mulVec_of_table hT (B.submatrix id P) z
  change readPeriodVector θ (periodBlockMatrix T (B.submatrix id P) *ᵥ z) =
    D.submatrix id P *ᵥ readPeriodVector θ z at mul
  rw [solve, mulVec_mulVec, ← Matrix.col_mul_eq_mulVec_col] at mul
  change read (B i j - fun a => (periodBlockMatrix T (B.submatrix id P) *ᵥ z) (i,a)) =
    D i j - (D.submatrix id P * (D.submatrix P P)⁻¹ * D.submatrix P id) i j
  rw [map_sub]
  exact congrArg (D i j - ·) (congrFun mul i)


end

noncomputable def tableFactorFromPrefix {n r : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (inverse : (Fin n → ℚ) → (Fin n → ℚ)) (B : Matrix (Fin r) (Fin r) (Fin n → ℚ)) (selected : List (Fin r)) (i : Fin selected.length) :
    (Fin n → ℚ) × (Fin r → Fin n → ℚ) :=
  let R := periodSchur T B (selected.take i.val).get
  let j := selected.get i
  (inverse (R j j), R j)

/-- Recompute the factors from the chosen prefixes after the search. -/
noncomputable def tableRecomputedFactors {n r : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (inverse : (Fin n → ℚ) → (Fin n → ℚ)) (B : Matrix (Fin r) (Fin r) (Fin n → ℚ)) (order : List (Fin r)) :
    List ((Fin n → ℚ) × (Fin r → Fin n → ℚ)) :=
  List.ofFn (tableFactorFromPrefix T inverse B (choosePeriodPivots T B order))

private theorem getPivots_poly {Γ : Ctx} {r : Γ.ι → ℕ}
    {S : ∀ i, List (Fin (r i))} (hS : Poly Γ S) :
    Poly Γ fun i => (S i).get := by
  apply Poly.lam (PolyEnum.fin hS.un_length)
  exact hS.weaken.list_get_apply Poly.var

theorem tableRecomputedFactors_poly {Γ : Ctx} {n r : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {B : ∀ i, Matrix (Fin (r i)) (Fin (r i)) (Fin (n i) → ℚ)}
    {inverse : ∀ i, (Fin (n i) → ℚ) → (Fin (n i) → ℚ)}
    (hInv : Poly (Γ.all fun i => Fin (n i) → ℚ) fun z => inverse z.1 z.2.1)
    {order : ∀ i, List (Fin (r i))}
    (hn : PolyU Γ n) (hr : PolyEnum Γ fun i => Fin (r i))
    (hT : Poly Γ T) (hB : Poly Γ B) (hOrder : Poly Γ order) :
    Poly Γ fun i => tableRecomputedFactors (T i) (inverse i) (B i) (order i) := by
  let en := PolyEnum.fin hn
  let S := fun i => choosePeriodPivots (T i) (B i) (order i)
  have hS : Poly Γ S := choosePeriodPivots_poly en hr hT hB hOrder
  let Δ := Γ.all fun i => Fin (S i).length
  have head : Poly Δ fun u => (S u.1).take u.2.1.val := Poly.var.fin_val.list_take hS.weaken
  have j : Poly Δ fun u => (S u.1).get u.2.1 := hS.weaken.list_get_apply Poly.var
  have R := periodSchur_poly en.weaken hr.weaken (PolyEnum.fin head.un_length)
    hT.weaken hB.weaken (getPivots_poly head)
  have row := R.app j
  have entry := row.app j
  have pair := (hInv.feed (f := inverse) Ctx.Le.refl.ext entry fun _ => trivial).mk row
  have data : Poly Γ fun i (j : Fin (S i).length) => tableFactorFromPrefix (T i) (inverse i) (B i) (S i) j :=
    Poly.lam (PolyEnum.fin hS.un_length) pair
  exact data.ofFn_fun

private theorem selectedSchur_reindex {E ι κ κ' : Type} [Field E]
    [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']
    (B : Matrix ι ι E) (P : κ → ι) (e : κ' ≃ κ) :
    selectedSchur B (P ∘ e) = selectedSchur B P := by
  unfold selectedSchur
  change B - (B.submatrix id P).submatrix id e *
    ((B.submatrix P P).submatrix e e)⁻¹ * (B.submatrix P id).submatrix e id = _
  rw [inv_submatrix_equiv, submatrix_mul_equiv, submatrix_mul_equiv,
    submatrix_id_id]

private def appendIndex {α : Type} (P : List α) (j : α) :
    Fin P.length ⊕ Unit ≃ Fin (P ++ [j]).length :=
  ((Equiv.sumCongr (Equiv.refl _) (Equiv.ofUnique Unit (Fin 1))).trans finSumFinEquiv).trans
    (finCongr (by simp))

private theorem get_appendIndex {α : Type} (P : List α) (j : α) :
    (P ++ [j]).get ∘ appendIndex P j = Sum.elim P.get (fun _ : Unit => j) := by
  funext i
  cases i with
  | inl i =>
    change (P ++ [j])[i.val]'(by simp) = P[i.val]
    exact List.getElem_append_left i.isLt
  | inr i =>
    have h : (Equiv.ofUnique Unit (Fin 1)) i = 0 := Subsingleton.elim _ _
    change (P ++ [j])[P.length + ((Equiv.ofUnique Unit (Fin 1)) i).val]'(by simp) = j
    rw [List.getElem_append_right (Nat.le_add_right _ _)]
    simp [h]

private theorem schur_appendList {E ι : Type} [Field E] (B : Matrix ι ι E)
    (P : List ι) (j : ι) (hP : IsUnit (B.submatrix P.get P.get).det)
    (hj : selectedSchur B P.get j j ≠ 0) :
    let P' := (P ++ [j]).get
    let S := selectedSchur B P.get
    IsUnit (B.submatrix P' P').det ∧
      selectedSchur B P' = S - (S j j)⁻¹ • vecMulVec (S.col j) (S.row j) := by
  have extend := selectedSchur_append B P.get j hP hj
  rw [← get_appendIndex] at extend
  change IsUnit (((B.submatrix (P ++ [j]).get (P ++ [j]).get).submatrix
    (appendIndex P j) (appendIndex P j)).det) ∧ _ at extend
  rw [det_submatrix_equiv_self, selectedSchur_reindex] at extend
  exact extend

private noncomputable def factorsFromSelected {n r : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (inverse : (Fin n → ℚ) → (Fin n → ℚ)) (B : Matrix (Fin r) (Fin r) (Fin n → ℚ)) (P : List (Fin r)) :
    List ((Fin n → ℚ) × (Fin r → Fin n → ℚ)) :=
  List.ofFn (tableFactorFromPrefix T inverse B P)

private theorem factorsFromSelected_append {n r : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (inverse : (Fin n → ℚ) → (Fin n → ℚ)) (B : Matrix (Fin r) (Fin r) (Fin n → ℚ)) (P : List (Fin r)) (j : Fin r) :
    factorsFromSelected T inverse B (P ++ [j]) =
      factorsFromSelected T inverse B P ++
        [(inverse (periodSchur T B P.get j j), periodSchur T B P.get j)] := by
  unfold factorsFromSelected
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    simp only [List.getElem_ofFn]
    by_cases hi : i < P.length
    · rw [List.getElem_append_left (by simpa using hi), List.getElem_ofFn]
      simp only [tableFactorFromPrefix, List.get_eq_getElem, List.getElem_append_left hi]
      rw [show periodSchur T B (List.take i (P ++ [j])).get =
        periodSchur T B (P.take i).get from congrArg (fun L : List (Fin r) => periodSchur T B L.get)
          (List.take_append_of_le_length hi.le)]
    · have eq : i = P.length := by simp at hi1; omega
      subst i
      rw [List.getElem_append_right (by simp)]
      simp only [tableFactorFromPrefix, List.get_eq_getElem,
        List.getElem_append_right (Nat.le_refl P.length), Nat.sub_self, List.getElem_cons_zero, List.length_ofFn]
      rw [show periodSchur T B (List.take P.length (P ++ [j])).get =
        periodSchur T B P.get from congrArg (fun L : List (Fin r) => periodSchur T B L.get)
          List.take_append_length]

private theorem schur_symm {E ι κ : Type} [Field E] [Fintype κ] [DecidableEq κ]
    {B : Matrix ι ι E} (hs : B.IsSymm) (P : κ → ι) :
    (selectedSchur B P).IsSymm := by
  have eq : Bᵀ = B := hs
  show (selectedSchur B P)ᵀ = selectedSchur B P
  simp only [selectedSchur, transpose_sub, transpose_mul, transpose_nonsing_inv,
    transpose_submatrix, eq, Matrix.mul_assoc]

variable {n r : ℕ} {F : Type} [Field F] [NumberField F]
  {θ : Basis (Fin n) ℚ F} {T : Fin n → Fin n → Fin n → ℚ}

/-- The Schur-based search returns the exact same written list as successive
symmetric elimination on the original matrix. -/
theorem tableRecomputedFactors_eq (hT : IsMultiplicationTable θ T)
    (inverse : (Fin n → ℚ) → (Fin n → ℚ))
    (invOK : ∀ x, x ≠ 0 → θ.equivFun.symm (inverse x) = (θ.equivFun.symm x)⁻¹)
    (B : Matrix (Fin r) (Fin r) (Fin n → ℚ)) (order : List (Fin r))
    (symmetric : (B.map θ.equivFun.symm).IsSymm) :
    tableRecomputedFactors T inverse B order =
      (eliminateSymmetric (periodProduct T) inverse B order).2 := by
  classical
  let D := B.map θ.equivFun.symm
  let read := θ.equivFun.symm
  let R := fun (P : List (Fin r)) => periodSchur T B P.get
  have sem (P : List (Fin r)) (hP : IsUnit (D.submatrix P.get P.get).det) :
      (R P).map read = selectedSchur D P.get := primePowerSchur_eq hT B P.get hP
  have unitNil : IsUnit (D.submatrix ([] : List (Fin r)).get ([] : List (Fin r)).get).det := by
    let _ : IsEmpty (Fin ([] : List (Fin r)).length) := inferInstanceAs (IsEmpty (Fin 0))
    rw [Matrix.det_isEmpty]
    exact isUnit_one
  have nilR : R [] = B := by
    have fieldEq := sem [] unitNil
    apply Matrix.ext
    intro i j
    apply read.injective
    change ((R []).map read) i j = D i j
    rw [fieldEq]
    simp [selectedSchur]
  have run (P : List (Fin r)) (tail : List (Fin r))
      (hP : IsUnit (D.submatrix P.get P.get).det) :
      factorsFromSelected T inverse B (tail.foldl (advancePeriodPivots T B) P) =
        factorsFromSelected T inverse B P ++
          (eliminateSymmetric (periodProduct T) inverse (R P) tail).2 := by
    induction tail generalizing P with
    | nil => simp [eliminateSymmetric]
    | cons j tail ih =>
      by_cases zero : periodSchur T B P.get j j = 0
      · have zeroR : R P j j = 0 := zero
        simpa only [List.foldl_cons, advancePeriodPivots, zero, zeroR, ite_true, eliminateSymmetric] using ih P hP
      · have pivot : selectedSchur D P.get j j ≠ 0 := by
          rw [← sem P hP, Matrix.map_apply]
          exact fun h => zero (read.injective (h.trans read.map_zero.symm))
        obtain ⟨hu, huEq⟩ := schur_appendList D P j hP pivot
        have residual : R (P ++ [j]) =
            R P - weightedOuter (periodProduct T) (inverse (R P j j)) (R P j) := by
          apply Matrix.ext
          intro a b
          apply read.injective
          change ((R (P ++ [j])).map read) a b = read
            (R P a b - periodProduct T (inverse (R P j j))
              (periodProduct T (R P j a) (R P j b)))
          rw [sem _ hu, huEq]
          rw [map_sub read, decode_periodProduct_of_table hT,
            decode_periodProduct_of_table hT, invOK _ zero]
          have entry (i k : Fin r) : read (R P i k) = selectedSchur D P.get i k :=
            congrFun₂ (sem P hP) i k
          rw [entry, entry, entry, entry]
          simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, vecMulVec_apply,
            Matrix.col_apply, Matrix.row_apply]
          rw [(schur_symm symmetric P.get).apply j a]
        rw [List.foldl_cons]
        change factorsFromSelected T inverse B
          (tail.foldl (advancePeriodPivots T B) (if R P j j = 0 then P else P ++ [j])) = _
        have zeroR : R P j j ≠ 0 := zero
        simp only [ite_eq_right zeroR, eliminateSymmetric]
        rw [ih _ hu, factorsFromSelected_append, residual, List.append_assoc]
        rfl
  change factorsFromSelected T inverse B (order.foldl (advancePeriodPivots T B) []) = _
  simpa only [nilR, show factorsFromSelected T inverse B [] = [] from rfl, List.nil_append] using run [] order unitNil


end PrimeFiltration
