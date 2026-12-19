import PrimeFiltration.PeriodPivotSearch
import PrimeFiltration.PeriodDiagonalization
import PrimeFiltration.SchurPivot

namespace PrimeFiltration.OneField
open QL NumberField Module Matrix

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
    (B : Matrix (Fin r) (Fin r) (Fin n → ℚ)) (P : List (Fin r)) :
    List ((Fin n → ℚ) × (Fin r → Fin n → ℚ)) :=
  List.ofFn (factorFromPrefix T B P)

private theorem factorsFromSelected_append {n r : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (B : Matrix (Fin r) (Fin r) (Fin n → ℚ)) (P : List (Fin r)) (j : Fin r) :
    factorsFromSelected T B (P ++ [j]) =
      factorsFromSelected T B P ++
        [(periodInverse T (periodSchur T B P.get j j), periodSchur T B P.get j)] := by
  unfold factorsFromSelected
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    simp only [List.getElem_ofFn]
    by_cases hi : i < P.length
    · rw [List.getElem_append_left (by simpa using hi), List.getElem_ofFn]
      simp only [factorFromPrefix, List.get_eq_getElem, List.getElem_append_left hi]
      rw [show periodSchur T B (List.take i (P ++ [j])).get =
        periodSchur T B (P.take i).get from congrArg (fun L : List (Fin r) => periodSchur T B L.get)
          (List.take_append_of_le_length hi.le)]
    · have eq : i = P.length := by simp at hi1; omega
      subst i
      rw [List.getElem_append_right (by simp)]
      simp only [factorFromPrefix, List.get_eq_getElem,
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

variable {p n r : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ F} {A : Fin n → Finset (ZMod p)}

/-- The Schur-based search returns the exact same written list as successive
symmetric elimination on the original matrix. -/
theorem recomputedPeriodFactors_eq (hz : IsPrimitiveRoot ζ p)
    (pres : IsPeriodPresentation ζ F θ A) (size : ∀ i, (A i).card = finrank F K)
    (B : Matrix (Fin r) (Fin r) (Fin n → ℚ)) (order : List (Fin r))
    (symmetric : (B.map θ.equivFun.symm).IsSymm) :
    let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
    recomputedPeriodFactors T B order =
      (eliminateSymmetric (periodProduct T) (periodInverse T) B order).2 := by
  classical
  let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
  let D := B.map θ.equivFun.symm
  let read := θ.equivFun.symm
  let R := fun (P : List (Fin r)) => periodSchur T B P.get
  have sem (P : List (Fin r)) (hP : IsUnit (D.submatrix P.get P.get).det) :
      (R P).map read = selectedSchur D P.get := periodSchur_eq hz pres size B P.get hP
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
      factorsFromSelected T B (tail.foldl (advancePeriodPivots T B) P) =
        factorsFromSelected T B P ++
          (eliminateSymmetric (periodProduct T) (periodInverse T) (R P) tail).2 := by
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
            R P - weightedOuter (periodProduct T) (periodInverse T (R P j j)) (R P j) := by
          apply Matrix.ext
          intro a b
          apply read.injective
          change ((R (P ++ [j])).map read) a b = read
            (R P a b - periodProduct T (periodInverse T (R P j j))
              (periodProduct T (R P j a) (R P j b)))
          rw [sem _ hu, huEq]
          rw [map_sub read, decode_periodProduct hz pres size,
            decode_periodProduct hz pres size, decode_periodInverse hz pres size _ zero]
          have entry (i k : Fin r) : read (R P i k) = selectedSchur D P.get i k :=
            congrFun₂ (sem P hP) i k
          rw [entry, entry, entry, entry]
          simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, vecMulVec_apply,
            Matrix.col_apply, Matrix.row_apply]
          rw [(schur_symm symmetric P.get).apply j a]
        rw [List.foldl_cons]
        change factorsFromSelected T B
          (tail.foldl (advancePeriodPivots T B) (if R P j j = 0 then P else P ++ [j])) = _
        have zeroR : R P j j ≠ 0 := zero
        simp only [ite_eq_right zeroR, eliminateSymmetric]
        rw [ih _ hu, factorsFromSelected_append, residual, List.append_assoc]
        rfl
  change factorsFromSelected T B (order.foldl (advancePeriodPivots T B) []) = _
  simpa only [nilR, show factorsFromSelected T B [] = [] from rfl, List.nil_append] using run [] order unitNil

end PrimeFiltration.OneField
