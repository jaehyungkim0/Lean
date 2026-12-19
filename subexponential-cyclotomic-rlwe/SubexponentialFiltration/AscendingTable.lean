import SubexponentialFiltration.BinaryStage
import SubexponentialFiltration.BinaryInitial

namespace SubexponentialFiltration

open QL QL.P01 Shape Matrix Module NumberField PrimeFiltration OneField
open scoped ENNReal

/-- The ascending pass with the exact scale check and coefficient reset
at each insertion. A stage receives only the earlier certified rows. -/
noncomputable def ascendingTable [Part3.Apps] [Pow2Rule]
    {n N : ℕ} (m J A P attempts : ℕ) [NeZero m] (Θ : ℕ → ℕ)
    (D₀ : Matrix (Fin N) (Fin n) ℚ) (T : Fin n → Fin n → Fin n → ℚ) (one : Fin n → ℚ)
    (x : WrittenLattice n 2) (X Xinner : ℚ) (r : ℕ → ℚ)
    (initial : BinaryRows n) (det : BinaryDetMajorants n) :
    Alg (WrittenImprovementSig n) (Option (BinaryRows n)) :=
  binaryPass (List.range' 2 (J-1)) (2*·) attempts initial fun j rows =>
    binaryStage m j A P (Θ j) D₀ T one x X Xinner (binarySchedule A r) (binaryRowRead rows) det

/-- A prefix of the ascending table records only even degrees, and each
majorant is bounded by its scheduled scale. -/
def AscendingRows {n : ℕ} {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    (θ : Basis (Fin n) ℚ F) (U : LatData F (Fin 2)) (X : ℚ) (S : ℕ → ℚ)
    (j : ℕ) (rows : BinaryRows n) : Prop :=
  ∀ k < j, let a := binaryRowRead rows (2*k)
    (U.weylN ((2*k) • ω 2 1)).IsMajorized (decodeWeylMajorant θ ⟨_,a⟩).2 ∧ a.2.2 ≤ X^(2*k)*S k

theorem ascendingRows_insert {n : ℕ} {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    {θ : Basis (Fin n) ℚ F} {U : LatData F (Fin 2)} {X : ℚ} {S : ℕ → ℚ}
    {j : ℕ} {rows : BinaryRows n} {a : StoredRow n (2*j)}
    (old : AscendingRows θ U X S j rows)
    (good : (U.weylN ((2*j) • ω 2 1)).IsMajorized (decodeWeylMajorant θ ⟨_,a⟩).2)
    (bound : a.2.2 ≤ X^(2*j)*S j) :
    AscendingRows θ U X S (j+1) (⟨2*j,a⟩ :: rows) := by
  intro k lt
  dsimp only
  by_cases eq : k = j
  · subst k
    rw [binaryRowRead_here]
    exact ⟨good,bound⟩
  · have ne : 2*j ≠ 2*k := by omega
    rw [binaryRowRead_other rows a ne]
    exact old k (by omega)

private theorem range'_cut_index {J j : ℕ} {u v : List ℕ}
    (e : List.range' 2 (J-1) = u ++ j :: v) : j = 2+u.length ∧ j ≤ J := by
  have hk : u.length < J-1 := by
    have h := congrArg List.length e
    simp at h
    omega
  have h := congrArg (fun xs : List ℕ => xs[u.length]?) e
  have index : (List.range' 2 (J-1))[u.length]? = some (2+u.length) := by
    rw [List.getElem?_eq_getElem (by simpa using hk), List.getElem_range']
    simp
  rw [index, List.getElem?_append_right le_rfl, Nat.sub_self] at h
  exact ⟨(Option.some.inj h).symm, by have := Option.some.inj h; omega⟩

theorem ascendingTable_spec [Part3.Apps] [Pow2Rule]
    {n N m J A P attempts : ℕ} [NeZero m] (Θ : ℕ → ℕ) (hJ : 1 ≤ J)
    {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    (θ : Basis (Fin n) ℚ F) (U : LatData F (Fin 2))
    (D₀ : Matrix (Fin N) (Fin n) ℚ) (T : Fin n → Fin n → Fin n → ℚ)
    (one : Fin n → ℚ) (x : WrittenLattice n 2) (X Xinner : ℚ) (r : ℕ → ℚ)
    (initial : BinaryRows n) (det : BinaryDetMajorants n)
    (initialGood : AscendingRows θ U X (binarySchedule A r) 2 initial)
    (ans : AllowedAnswers (WrittenImprovementSig n))
    (laws : Laws (WrittenImprovementSig n)) (ε : ℝ≥0∞)
    (valid : ∀ j, 2 ≤ j → j ≤ J → ∀ rows,
      AscendingRows θ U X (binarySchedule A r) j rows →
        let run := binaryStage m j A P (Θ j) D₀ T one x X Xinner (binarySchedule A r) (binaryRowRead rows) det
        (∀ answers, run.Sure answers (fun out => ∀ a ∈ out,
          (U.weylN ((2*j) • ω 2 1)).IsMajorized (decodeWeylMajorant θ ⟨_,a⟩).2 ∧
          a.2.2 = X^(2*j)*binarySchedule A r j)) ∧
        ((∀ W : U.lat.Saturated, moduleRank W.1 = 1 → U.lat.metric.degree W.1 ≤ Real.log X/2) →
          run.prob laws (· = none) ≤ ε)) :
    let run := ascendingTable m J A P attempts Θ D₀ T one x X Xinner r initial det
    run.Sure ans (fun out => ∀ rows ∈ out, AscendingRows θ U X (binarySchedule A r) (J+1) rows) ∧
    ((∀ W : U.lat.Saturated, moduleRank W.1 = 1 → U.lat.metric.degree W.1 ≤ Real.log X/2) →
      run.prob laws (· = none) ≤ (J-1 : ℕ)*ε^attempts) := by
  intro run
  let I (u : List ℕ) := AscendingRows θ U X (binarySchedule A r) (2 + u.length)
  let indices := List.range' 2 (J-1)
  let step j rows :=
    binaryStage m j A P (Θ j) D₀ T one x X Xinner (binarySchedule A r) (binaryRowRead rows) det
  have finish : 2 + indices.length = J+1 := by simp [indices]; omega
  have pres u j v rows (eq : indices = u ++ j :: v) (inv : I u rows)
      (a : StoredRow n (2*j)) (out : (step j rows).Out ans (some a) ∨ (step j rows).Out laws.ans (some a)) :
      I (u ++ [j]) (⟨2*j,a⟩ :: rows) := by
    obtain ⟨he,hj⟩ := range'_cut_index eq
    have inv' : AscendingRows θ U X (binarySchedule A r) j rows := he.symm ▸ inv
    have cert := (valid j (by omega) hj rows inv').1
    have h : (U.weylN ((2*j) • ω 2 1)).IsMajorized (decodeWeylMajorant θ ⟨_,a⟩).2 ∧
        a.2.2 = X^(2*j)*binarySchedule A r j :=
      out.elim (fun o => cert ans _ o a rfl) (fun o => cert laws.ans _ o a rfl)
    have length : 2+(u ++ [j]).length = j+1 := by simp [he, Nat.add_assoc]
    change AscendingRows θ U X (binarySchedule A r) (2+(u ++ [j]).length) _
    rw [length]
    exact ascendingRows_insert inv' h.1 h.2.le
  constructor
  · have h := (binaryPass_spec (attempts := attempts) (step := step) ans laws I initialGood pres
      1 (fun _ _ _ _ _ _ => Alg.prob_le_one (ans := laws.ans))).1
    exact h.mono (fun out good rows mem => by
      have inv := good rows mem
      change AscendingRows θ U X (binarySchedule A r) (2+indices.length) rows at inv
      rwa [finish] at inv)
  · intro promise
    have h := (binaryPass_spec (attempts := attempts) (step := step) ans laws I initialGood pres ε
      (fun u j v rows eq inv => by
        obtain ⟨he,hj⟩ := range'_cut_index eq
        exact (valid j (by omega) hj rows (he.symm ▸ inv)).2 promise)).2
    change (binaryPass indices (2*·) attempts initial step).prob laws (· = none) ≤ _
    simpa only [indices,List.length_range'] using h

end SubexponentialFiltration
