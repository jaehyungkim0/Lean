import SubexponentialFiltration.DescendingStage
import SubexponentialFiltration.BinaryPass

namespace SubexponentialFiltration

open QL QL.P01 Shape PrimeFiltration OneField Module NumberField
open scoped ENNReal

/-- Degree one is left for the final unnormalized descent, whose
integral output must retain the lower metric bound. -/
noncomputable def descendingTable [Part3.Apps] [Pow2Rule] {n : ℕ}
    (m J P c attempts : ℕ) (T : Fin n → Fin n → Fin n → ℚ) (one : Fin n → ℚ)
    (x : WrittenLattice n 2) (Z : ℚ) (initial : BinaryRows n) (det : BinaryDetMajorants n) :
    Alg SamplingAndCoins (Option (BinaryRows n)) :=
  binaryPass (List.range' 2 (J-1)).reverse id attempts initial fun k rows =>
    descendingStage m k P c T one x Z (binaryRowRead rows) det

/-- Previously descended rows have their new scale. All other indices
still read exactly the ascending table. -/
def DescendingRows {n : ℕ} {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    (θ : Basis (Fin n) ℚ F) (U : LatData F (Fin 2)) (Z : ℚ) (P c J next : ℕ)
    (initial rows : BinaryRows n) : Prop :=
  (∀ k, next < k → k ≤ J → let a := binaryRowRead rows k
    ((U.weylN (k • ω 2 1)).IsMajorized (decodeWeylMajorant θ ⟨_,a⟩).2 ∧
      a.2.2 = descentTarget P c k Z)) ∧
  ∀ k, k ≤ next ∨ J < k → binaryRowRead rows k = binaryRowRead initial k

theorem descendingRows_insert {n : ℕ} {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    {θ : Basis (Fin n) ℚ F} {U : LatData F (Fin 2)} {Z : ℚ} {P c J j : ℕ}
    {initial rows : BinaryRows n} (hj : 1 ≤ j) (hi : j ≤ J)
    {a : StoredRow n j} (old : DescendingRows θ U Z P c J j initial rows)
    (good : (U.weylN (j • ω 2 1)).IsMajorized (decodeWeylMajorant θ ⟨_,a⟩).2 ∧
      a.2.2 = descentTarget P c j Z) :
    DescendingRows θ U Z P c J (j-1) initial (⟨j,a⟩ :: rows) := by
  constructor
  · intro k hlo hhi
    change (U.weylN (k • ω 2 1)).IsMajorized
      (decodeWeylMajorant θ ⟨_,binaryRowRead (⟨j,a⟩ :: rows) k⟩).2 ∧
      (binaryRowRead (⟨j,a⟩ :: rows) k).2.2 = descentTarget P c k Z
    by_cases e : k = j
    · subst k
      rw [show binaryRowRead (⟨j,a⟩ :: rows) j = a from binaryRowRead_here rows a]
      exact good
    · rw [binaryRowRead_other _ _ (Ne.symm e)]
      exact old.1 k (by omega) hhi
  · intro k outside
    rw [binaryRowRead_other _ _ (by rcases outside with h | h <;> omega)]
    exact old.2 k (by rcases outside with h | h <;> omega)

theorem descending_enumeration {J j : ℕ} {u v : List ℕ}
    (e : (List.range' 2 (J-1)).reverse = u ++ j :: v) :
    j = J-u.length ∧ 2 ≤ j ∧ j ≤ J := by
  have hk : u.length < J-1 := by
    have h := congrArg List.length e
    simp at h
    omega
  have h := congrArg (fun xs : List ℕ => xs[u.length]?) e
  have idx : (List.range' 2 (J-1)).reverse[u.length]? = some (J-u.length) := by
    rw [List.getElem?_eq_getElem (by simpa using hk),List.getElem_reverse,List.getElem_range']
    simp only [List.length_range']
    congr 1
    omega
  rw [idx,List.getElem?_append_right le_rfl,Nat.sub_self] at h
  have eq := (Option.some.inj h).symm
  exact ⟨eq,by omega,by omega⟩

theorem descendingTable_spec [Part3.Apps] [Pow2Rule]
    {n m J P c attempts : ℕ} {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    (θ : Basis (Fin n) ℚ F) (U : LatData F (Fin 2))
    (T : Fin n → Fin n → Fin n → ℚ) (one : Fin n → ℚ) (x : WrittenLattice n 2)
    (Z : ℚ) (initial : BinaryRows n) (det : BinaryDetMajorants n) (hJ : 1 ≤ J)
    (ans : AllowedAnswers SamplingAndCoins)
    (valid : ∀ j, 2 ≤ j → j ≤ J → ∀ rows,
      DescendingRows θ U Z P c J j initial rows →
      let run := descendingStage m j P c T one x Z (binaryRowRead rows) det
      (∀ answers, run.Sure answers (fun out => ∀ a ∈ out,
        (U.weylN (j • ω 2 1)).IsMajorized (decodeWeylMajorant θ ⟨_,a⟩).2 ∧ a.2.2 = descentTarget P c j Z)) ∧
      run.prob gauss (· = none) ≤ 1/4) :
    let run := descendingTable m J P c attempts T one x Z initial det
    run.Sure ans (fun out => ∀ rows ∈ out, DescendingRows θ U Z P c J 1 initial rows) ∧
    run.prob gauss (· = none) ≤ (J-1 : ℕ)*(1/4 : ℝ≥0∞)^attempts := by
  intro run
  let I (u : List ℕ) := DescendingRows θ U Z P c J (J-u.length) initial
  let indices := (List.range' 2 (J-1)).reverse
  let step j rows := descendingStage m j P c T one x Z (binaryRowRead rows) det
  have first : I [] initial := by
    change DescendingRows θ U Z P c J J initial initial
    exact ⟨fun _ h hi => (not_lt_of_ge hi h).elim,fun _ _ => rfl⟩
  have last : J-indices.length = 1 := by simp [indices]; omega
  have preserve u j v rows (eq : indices = u ++ j :: v) (inv : I u rows) (a : StoredRow n j)
      (out : (step j rows).Out ans (some a) ∨ (step j rows).Out gauss.ans (some a)) :
      I (u ++ [j]) (⟨j,a⟩ :: rows) := by
    obtain ⟨e,hj,hi⟩ := descending_enumeration eq
    have old : DescendingRows θ U Z P c J j initial rows := e.symm ▸ inv
    have cert := (valid j hj hi rows old).1
    have good : (U.weylN (j • ω 2 1)).IsMajorized (decodeWeylMajorant θ ⟨_,a⟩).2 ∧
        a.2.2 = descentTarget P c j Z :=
      out.elim (fun o => cert ans _ o a rfl) (fun o => cert gauss.ans _ o a rfl)
    have len : J-(u ++ [j]).length = j-1 := by simp; omega
    change DescendingRows θ U Z P c J (J-(u ++ [j]).length) initial _
    rw [len]
    exact descendingRows_insert (by omega) hi old good
  have spec := binaryPass_spec (attempts := attempts) (step := step) (indices := indices)
    (degree := id) ans gauss I first preserve (1/4) (fun u j v rows eq inv => by
      obtain ⟨e,hj,hi⟩ := descending_enumeration eq
      exact (valid j hj hi rows (e.symm ▸ inv)).2)
  refine ⟨spec.1.mono (fun out good rows mem => ?_),?_⟩
  · have inv := good rows mem
    change DescendingRows θ U Z P c J (J-indices.length) initial rows at inv
    rwa [last] at inv
  · simpa only [run,descendingTable,step,indices,List.length_reverse,List.length_range'] using spec.2

end SubexponentialFiltration
