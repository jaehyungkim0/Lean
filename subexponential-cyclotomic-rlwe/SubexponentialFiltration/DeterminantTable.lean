import SubexponentialFiltration.BinaryDeterminant
import SubexponentialFiltration.ScalarEvents
import QL.Text.Alg.Loops.Attempts

namespace SubexponentialFiltration

open QL QL.P01 Shape Matrix Module NumberField PrimeFiltration OneField RankOne
open scoped ENNReal

abbrev StoredDet (n k : ℕ) := WrittenNormalizedMajorant n (writtenShapeRank (k • ω 2 2))
abbrev BinaryDets (n : ℕ) := List (Σ k, StoredDet n k)

def binaryDetRead {n : ℕ} (list : BinaryDets n) : BinaryDetMajorants n := fun k =>
  (list.findSome? fun w => if eq : w.1 = k then some (eq ▸ w.2) else none).getD (0,0,0)

private theorem binaryDetRead_spec {n : ℕ} {list : BinaryDets n}
    (P : (k : ℕ) → StoredDet n k → Prop)
    (all : ∀ w ∈ list, P w.1 w.2) {k : ℕ} (mem : ∃ w ∈ list, w.1 = k) :
    P k (binaryDetRead list k) := by
  induction list with
  | nil => simp at mem
  | cons w ws ih =>
    by_cases e : w.1 = k
    · subst k
      simpa [binaryDetRead] using
        all w List.mem_cons_self
    · simpa only [binaryDetRead,List.findSome?_cons,dite_eq_right e] using
        ih (fun u uMem => all u (List.mem_cons_of_mem _ uMem)) (by
          obtain ⟨u,hu,eq⟩ := mem
          have hu' : u ∈ ws := by
            rcases List.mem_cons.mp hu with h | h
            · exact (e (h ▸ eq)).elim
            · exact h
          exact ⟨u,hu',eq⟩)

noncomputable def binaryDetTrial {n : ℕ} (m attempts : ℕ)
    (T : Fin (n+1) → Fin (n+1) → Fin (n+1) → ℚ) (one : Fin (n+1) → ℚ)
    (x : WrittenLattice (n+1) 2) (k : ℕ) :
    Alg SamplingAndCoins (Option ((j : ℕ) × StoredDet (n+1) j)) :=
  (Alg.tries attempts (binaryDeterminant m T one x k)).bind fun out =>
    Alg.step [] (out.map fun form => ⟨k,form⟩)

noncomputable def binaryDetTable {n : ℕ} (m J attempts : ℕ)
    (T : Fin (n+1) → Fin (n+1) → Fin (n+1) → ℚ) (one : Fin (n+1) → ℚ)
    (x : WrittenLattice (n+1) 2) :
    Alg SamplingAndCoins (Option (BinaryDets (n+1))) :=
  Alg.mapTry (List.range (J+1)) (binaryDetTrial m attempts T one x)

def detTableEvents (n m J attempts : ℕ) : ℕ :=
  1+(J+1)*(1+(attempts*(scalarChainEvents (periodSeedDepth m n)+1)+1))

theorem binaryDetTable_events {n : ℕ} (m J attempts : ℕ)
    (T : Fin (n+1) → Fin (n+1) → Fin (n+1) → ℚ) (one : Fin (n+1) → ℚ)
    (x : WrittenLattice (n+1) 2) :
    (binaryDetTable m J attempts T one x).events (.on ⊤) ≤ (detTableEvents (n+1) m J attempts : ℝ≥0∞) := by
  unfold binaryDetTable detTableEvents
  push_cast
  have bound k : (binaryDetTrial m attempts T one x k).events (.on ⊤) ≤
      (attempts : ℝ≥0∞)*((scalarChainEvents (periodSeedDepth m (n+1)) : ℝ≥0∞)+1)+1 := by
    unfold binaryDetTrial
    exact events_bind_step (events_tries attempts (binaryDeterminant_events m T one x k))
  simpa only [List.length_range,Nat.cast_add,Nat.cast_one] using
    (events_mapTry (l := List.range (J+1)) fun k _ => bound k)

private theorem forall₂_tagged {α : Type} {P : ℕ → α → Prop} {tag : α → ℕ}
    {xs : List ℕ} {ys : List α}
    (h : List.Forall₂ (fun k y => tag y = k ∧ P k y) xs ys) :
    (∀ y ∈ ys, P (tag y) y) ∧ (∀ k ∈ xs, ∃ y ∈ ys, tag y = k) := by
  induction h with
  | nil => simp
  | @cons a b l₁ l₂ head tail ih =>
    constructor
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | h
      · exact head.1.symm ▸ head.2
      · exact ih.1 _ h
    · intro k hk
      rcases List.mem_cons.mp hk with rfl | h
      · exact ⟨b,List.mem_cons_self,head.1⟩
      · obtain ⟨y,hy,eq⟩ := ih.2 k h
        exact ⟨y,List.mem_cons_of_mem _ hy,eq⟩

set_option maxHeartbeats 1200000 in
theorem binaryDetTable_spec
    {m n J attempts : ℕ} [NeZero m] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {m} ℚ K] {ζ : K} {F : IntermediateField ℚ K} [IsTotallyReal F]
    {θ : Basis (Fin (n+1)) ℚ F} {T : Fin (n+1) → Fin (n+1) → Fin (n+1) → ℚ}
    (root : IsPrimitiveRoot ζ m) (B : Basis (Fin (n+1)) ℤ (𝓞 F)) (hB : ∀ i, (B i : F) = θ i)
    (hT : IsMultiplicationTable θ T) (one : Fin (n+1) → ℚ) (hOne : θ.equivFun.symm one = 1)
    (U : LatData F (Fin 2)) (x : WrittenLattice (n+1) 2) (hx : IsEncodingOf θ x U.lat)
    (v₀ : Place F) (answers : AllowedAnswers SamplingAndCoins) :
    let run := binaryDetTable m J attempts T one x
    run.Sure answers (fun out => ∀ a ∈ out, ∀ k ≤ J,
      let A := (decodeWeylMajorant θ ⟨k • ω 2 2,binaryDetRead a k⟩).2
      (U.weylN (k • ω 2 2)).IsMajorized A ∧
        A.logBound ≤ 2*(k*U.lat.deg)+1+
          2*Real.log (320*(((n+1)*m : ℕ) : ℝ)*(n+1 : ℕ)*√(periodRootLog (n+1) : ℝ))) ∧
    run.prob gauss (· = none) ≤ (J+1 : ℕ)*(1/2 : ℝ≥0∞)^attempts := by
  intro run
  let P (k : ℕ) (a : StoredDet (n+1) k) :=
    let A := (decodeWeylMajorant θ ⟨k • ω 2 2,a⟩).2
    (U.weylN (k • ω 2 2)).IsMajorized A ∧ A.logBound ≤ 2*(k*U.lat.deg)+1+
      2*Real.log (320*(((n+1)*m : ℕ) : ℝ)*(n+1 : ℕ)*√(periodRootLog (n+1) : ℝ))
  have raw k := binaryDeterminant_spec root B hB hT one hOne U x hx v₀ k answers
  constructor
  · intro out trace a mem k hk
    have e : out = some a := mem
    subst out
    have traces : List.Forall₂ (fun j b => (binaryDetTrial m attempts T one x j).Out answers (some b))
        (List.range (J+1)) a := Alg.out_mapTry trace
    have tags : List.Forall₂ (fun j (b : (i : ℕ) × StoredDet (n+1) i) => b.1 = j ∧ P b.1 b.2)
        (List.range (J+1)) a := by
      refine List.Forall₂.imp ?_ traces
      intro j b h
      obtain ⟨o,got,re⟩ := Alg.out_bind.mp h
      have result := Alg.out_step.mp re
      cases o with
      | none => simp at result
      | some f =>
        simp only [Option.map_some, Option.some.injEq] at result
        subst b
        exact ⟨rfl,(raw _).1.sure _ (Alg.out_tries got) f rfl⟩
    have tags' := forall₂_tagged (P := fun _ b => P b.1 b.2) (tag := Sigma.fst) tags
    exact binaryDetRead_spec P tags'.1 (tags'.2 k (List.mem_range.mpr (by omega)))
  · unfold run binaryDetTable
    have h (k : ℕ) : (binaryDetTrial m attempts T one x k).prob gauss (· = none) ≤
          (1/2 : ℝ≥0∞)^attempts := by
      unfold binaryDetTrial
      rw [Alg.prob_bind_step]
      simpa only [Option.map_eq_none_iff] using
        Alg.prob_tries (N := attempts) (raw k).2
    simpa only [List.length_range] using Alg.prob_mapTry (l := List.range (J+1)) (fun k _ => h k)

end SubexponentialFiltration
