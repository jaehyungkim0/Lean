import SubexponentialFiltration.BinaryDeterminant
import SubexponentialFiltration.EventBudget
import SubexponentialFiltration.BinaryAscent
import SubexponentialFiltration.BinaryDescent
import SubexponentialFiltration.AscentParameters
import QL.Text.Alg.Loops.Attempts

namespace SubexponentialFiltration

open QL QL.P01 QL.Shape PrimeFiltration OneField
open scoped ENNReal

abbrev StoredRow (n : ℕ) (k : ℕ) :=
  WrittenNormalizedMajorant n (writtenShapeRank (k • ω 2 1))

abbrev BinaryRows (n : ℕ) := List (Σ k, StoredRow n k)

def binaryRowLookup {n : ℕ} (rows : BinaryRows n) (k : ℕ) : Option (StoredRow n k) :=
  rows.findSome? (fun entry => if eq : entry.1 = k then some (eq ▸ entry.2) else none)

def binaryRowRead {n : ℕ} (rows : BinaryRows n) : BinaryRowMajorants n :=
  fun k => (binaryRowLookup rows k).getD (0,0,0)

@[simp] theorem binaryRowLookup_here {n k : ℕ} (rows : BinaryRows n) (a : StoredRow n k) :
    binaryRowLookup (⟨k,a⟩ :: rows) k = some a := by simp [binaryRowLookup]

theorem binaryRowLookup_other {n k j : ℕ} (rows : BinaryRows n) (a : StoredRow n j) (ne : j ≠ k) :
    binaryRowLookup (⟨j,a⟩ :: rows) k = binaryRowLookup rows k := by
  simp [binaryRowLookup, ne]

@[simp] theorem binaryRowRead_here {n k : ℕ} (rows : BinaryRows n) (a : StoredRow n k) :
    binaryRowRead (⟨k,a⟩ :: rows) k = a := by simp [binaryRowRead]

theorem binaryRowRead_other {n k j : ℕ} (rows : BinaryRows n) (a : StoredRow n j) (ne : j ≠ k) :
    binaryRowRead (⟨j,a⟩ :: rows) k = binaryRowRead rows k := by
  simp [binaryRowRead,binaryRowLookup_other,ne]

noncomputable def binaryPassRound {S : Interface} {n : ℕ} (degree : ℕ → ℕ)
    (attempts : ℕ) (step : (j : ℕ) → BinaryRows n → Alg S (Option (StoredRow n (degree j))))
    (j : ℕ) (rows : BinaryRows n) :
    Alg S (BinaryRows n ⊕ Unit) :=
  (Alg.tries attempts (step j rows)).bind fun a =>
    Alg.step [] (a.elim (.inr ()) fun s => .inl (⟨degree j,s⟩ :: rows))

/-- The pass holds the written majorants already computed. It stops at
the first failed insertion, and can overwrite a row during descent. -/
noncomputable def binaryPass {S : Interface} {n : ℕ} (indices : List ℕ) (degree : ℕ → ℕ)
    (attempts : ℕ) (initial : BinaryRows n)
    (step : (j : ℕ) → BinaryRows n → Alg S (Option (StoredRow n (degree j)))) :
    Alg S (Option (BinaryRows n)) :=
  (Alg.forEachUntil indices initial (binaryPassRound degree attempts step)).bind fun o =>
    Alg.step [] (o.elim some (fun _ => none))

theorem binaryPass_spec {S : Interface} {n attempts : ℕ} {indices : List ℕ}
    {degree : ℕ → ℕ} {initial : BinaryRows n}
    {step : (j : ℕ) → BinaryRows n → Alg S (Option (StoredRow n (degree j)))}
    (ans : AllowedAnswers S) (laws : Laws S)
    (invariant : List ℕ → BinaryRows n → Prop) (start : invariant [] initial)
    (preserve : ∀ u j v rows, indices = u ++ j :: v → invariant u rows →
      ∀ a, ((step j rows).Out ans (some a) ∨ (step j rows).Out laws.ans (some a)) →
        invariant (u ++ [j]) (⟨degree j,a⟩ :: rows))
    (ε : ℝ≥0∞) (complete : ∀ u j v rows, indices = u ++ j :: v → invariant u rows →
      (step j rows).prob laws (· = none) ≤ ε) :
    let run := binaryPass indices degree attempts initial step
    run.Sure ans (fun out => ∀ rows ∈ out, invariant indices rows) ∧
    run.prob laws (· = none) ≤ indices.length*ε^attempts := by
  intro run
  let round := binaryPassRound degree attempts step
  constructor
  · have sure := Alg.Sure.forEachUntil (P := fun _ : Unit => True) invariant start
        (f := round) (l := indices) (ans := ans) ?_
    · unfold run binaryPass
      refine Alg.Sure.bind (R := fun out : Option (BinaryRows n) => ∀ rows ∈ out, invariant indices rows) sure ?_
      intro a h result got
      rw [Alg.out_step.mp got]
      cases a <;> simp_all
    · intro u j v rows eq inv result got
      obtain ⟨o,ho,done⟩ := Alg.out_bind.mp got
      have re := Alg.out_step.mp done
      cases o with
      | none =>
        rw [re]
        trivial
      | some a =>
        rw [re]
        exact preserve u j v rows eq inv a (Or.inl (Alg.out_tries ho))
  · have bounded := Alg.prob_forEachUntil_le (P := fun _ : Unit => False) (k := round)
        (E := laws.fn 0) (ans := laws.ans) (l := indices)
        invariant (fun _ => ε^attempts) start ?_
    · unfold run binaryPass
      rw [Alg.prob_bind_step]
      exact (Alg.prob_mono (ans := laws.ans) (fun a _ h => by cases a <;> simp_all)).trans
        (bounded.trans_eq (by simp))
    · intro u j v rows eq inv
      change (round j rows).prob laws _ ≤ ε^attempts
      unfold round binaryPassRound
      rw [Alg.prob_bind_step]
      refine (Alg.prob_mono (ans := laws.ans) ?_).trans (Alg.prob_tries (complete u j v rows eq inv))
      rintro (_ | a) out bad
      · rfl
      · exact (bad (preserve u j v rows eq inv a (Or.inr (Alg.out_tries out)))).elim

theorem binaryPass_events {S : Interface} {n : ℕ} (indices : List ℕ) (degree : ℕ → ℕ)
    (r : ℝ≥0∞) (attempts : ℕ) (initial : BinaryRows n)
    (step : (j : ℕ) → BinaryRows n → Alg S (Option (StoredRow n (degree j))))
    (bound : ∀ j ∈ indices, ∀ rows, (step j rows).events (.on ⊤) ≤ r) :
    (binaryPass indices degree attempts initial step).events (.on ⊤) ≤
      1+(indices.length : ℝ≥0∞)*(1+(attempts*(r+1)+1)) := by
  unfold binaryPass
  apply events_bind_step
  apply events_forEachUntil
  intro j mem rows
  unfold binaryPassRound
  exact events_bind_step (events_tries attempts (bound j mem rows))

/-- The actual ascending program for an already initialized plane.
Stage (j) computes the entry of degree (2j). The cutoff of every
internal free plane is `Xinner`. -/
noncomputable def binaryAscendingPass [Part3.Apps] [Pow2Rule]
    {n N : ℕ} (m J A P Θ attempts : ℕ) [NeZero m]
    (D₀ : Matrix (Fin N) (Fin n) ℚ) (T : Fin n → Fin n → Fin n → ℚ) (one : Fin n → ℚ)
    (x : WrittenLattice n 2) (X Xinner : ℚ) (scale : ℕ → ℚ)
    (initial : BinaryRows n) (det : BinaryDetMajorants n) :
    Alg (WrittenImprovementSig n) (Option (BinaryRows n)) :=
  binaryPass (List.range' 2 (J-1)) (2*·) attempts initial fun j rows =>
    let c := binaryAscentParameters (2*j) A P (X^(2*j)*scale (j-1))
    binaryAscent m j D₀ T one x (binaryRowRead rows) det
      c.center c.level Θ c.aspect Xinner A c.transverse c.pullback

/-- Descend through the smaller row degrees, using already computed
descent entries before the older ascent entries at the same degree. -/
noncomputable def binaryDescendingPass [Part3.Apps] [Pow2Rule]
    {n : ℕ} (m J attempts : ℕ)
    (T : Fin n → Fin n → Fin n → ℚ) (one : Fin n → ℚ) (x : WrittenLattice n 2)
    (initial : BinaryRows n) (det : BinaryDetMajorants n) :
    Alg SamplingAndCoins (Option (BinaryRows n)) :=
  binaryPass (List.range' 1 J).reverse id attempts initial fun j rows =>
    binaryDescent m j T one x (binaryRowRead rows) det

end SubexponentialFiltration
