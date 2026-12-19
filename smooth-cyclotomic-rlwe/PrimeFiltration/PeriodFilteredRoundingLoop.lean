import PrimeFiltration.PeriodLatticeRoundingSpec
import QL.Text.Alg.Loops.Attempts
import QL.Text.Alg.Semantics.Prob

namespace PrimeFiltration.OneField
open QL Matrix
open scoped ENNReal

variable {α : Type} {τ : α → Type} [Enc (∀ b, τ b)]

section Program
variable [DecidableEq α]

/-- An accepted answer replaces one functional. A failed step preserves
failure. -/
noncomputable def filteredRoundingRound
    (trial : (a : α) → (∀ b, τ b) → Alg SamplingAndCoins (Option (τ a)))
    (retries : ℕ) (a : α) : Option (∀ b, τ b) → Alg SamplingAndCoins (Option (∀ b, τ b))
  | none => pure none
  | some χ => (Alg.tries retries (trial a χ)).bind fun o =>
      Alg.step [] (o.map fun u => Function.update χ a u)

/-- Execute the rounding calls in the supplied increasing order. -/
noncomputable def filteredRoundingLoop
    (trial : (a : α) → (∀ b, τ b) → Alg SamplingAndCoins (Option (τ a)))
    (l : List α) (start : ∀ a, τ a) : Alg SamplingAndCoins (Option (∀ a, τ a)) :=
  Alg.forEach l (some start) (filteredRoundingRound trial (l.length+2))

end Program

private theorem filteredRoundingLoop_budget (R : ℕ) : (R : ℝ≥0∞) * (1/2)^(R+2) ≤ 1/4 := by
  have bound : (R : ℝ≥0∞) ≤ (2 : ℝ≥0∞)^R := by
    exact_mod_cast (Nat.lt_two_pow_self (n := R)).le
  calc
    _ ≤ (2 : ℝ≥0∞)^R * (1/2)^(R+2) := mul_le_mul_left bound _
    _ = _ := by
      rw [pow_add, ← mul_assoc, one_div, ← ENNReal.inv_pow, ENNReal.mul_inv_cancel]
      · rw [← ENNReal.inv_pow]; norm_num
      · positivity
      · exact ENNReal.pow_ne_top (by simp)

variable [LinearOrder α]
    {F I : Type} [Field F] [CharZero F] [Fintype I] {κ : α → Type} [∀ a, Fintype (κ a)]

/-- If each written attempt rounds the current intrinsic center, the bounded
loop returns the full intrinsic certificate. This statement applies to
every oracle for soundness and to the allowed Gaussian laws for failure. -/
theorem filteredRoundingLoop_spec (C : Filtered F I α κ)
    (T X : Matrix I I F) (ρ : α → ℚ) (B : Finset α)
    (l : List α) (memList : ∀ a, a ∈ l ↔ a ∈ B) (ordered : l.Pairwise (· < ·))
    (decode : (a : α) → τ a → κ a → F) (start : ∀ a, τ a)
    (trial : (a : α) → (∀ b, τ b) → Alg SamplingAndCoins (Option (τ a)))
    (answers : AllowedAnswers SamplingAndCoins) (D : ℕ)
    (localSpec : ∀ a ∈ B, ∀ (χ : ∀ b, τ b) (ans : AllowedAnswers SamplingAndCoins),
      let alg := trial a χ
      let center := (2⁻¹ : F) • C.center B X (fun b => decode b (χ b)) a
      alg.Asks ans (OnInstance D) ∧
        alg.Sure ans (fun o => ∀ u ∈ o, (C.L a).Rounded (C.hatLift a)
          (fromBlocks T 0 0 T) (ρ a) center (decode a u)) ∧
        alg.prob gauss (· = none) ≤ 1/2) :
    let alg := filteredRoundingLoop trial l start
    alg.Abides answers (OnInstance D) (fun o => ∀ χ ∈ o,
      C.Passed T B ρ X (fun a => decode a (χ a))) ∧
    alg.prob gauss (· = none) ≤ 1/4 := by
  classical
  let alg := filteredRoundingLoop trial l start
  let step := filteredRoundingRound trial (l.length+2)
  let Good (p : List α) (χ : ∀ a, τ a) :=
    ∀ a ∈ p, (C.L a).Rounded (C.hatLift a) (fromBlocks T 0 0 T) (ρ a)
      ((2⁻¹ : F) • C.center B X (fun b => decode b (χ b)) a) (decode a (χ a))
  let safe (p : List α) (o : Option (∀ a, τ a)) := ∀ χ ∈ o, Good p χ
  have stable (χ : ∀ a, τ a) {a : α} (u : τ a) {b : α} (h : b ≤ a) :
      C.center B X (fun c => decode c ((Function.update χ a u) c)) b =
        C.center B X (fun c => decode c (χ c)) b := by
    apply Filtered.center_congr
    intro c hc
    rw [Function.update_of_ne (ne_of_lt (hc.trans_le h))]
  have advance (p q : List α) (a : α) (split : l = p ++ a :: q)
      (χ : ∀ b, τ b) (inv : Good p χ) (ans : AllowedAnswers SamplingAndCoins) :
      (step a (some χ)).Abides ans (OnInstance D) (safe (p ++ [a])) ∧
      (step a (some χ)).prob gauss (· = none) ≤ (1/2)^(l.length+2) := by
    have mem : a ∈ B := (memList a).1 (by simp [split])
    obtain ⟨asks,sure,prob⟩ := localSpec a mem χ ans
    let upd (o : Option (τ a)) := o.map fun u => Function.update χ a u
    have earlier (b : α) (hb : b ∈ p) : b < a := by
      have order := split ▸ ordered
      exact (List.pairwise_append.1 order).2.2 b hb a (by simp)
    change ((Alg.tries (l.length+2) (trial a χ)).bind fun o => Alg.step [] (upd o)).Abides _ _ _ ∧ _
    refine ⟨⟨?_, asks.tries.bind fun _ _ => Alg.Asks.step⟩, ?_⟩
    · intro _ out χ' get
      obtain ⟨o, outO, rest⟩ := Alg.out_bind.mp out
      have eq : upd o = some χ' := (Alg.out_step.mp rest).symm.trans get
      cases o with
      | none => contradiction
      | some u =>
        have hχ : Function.update χ a u = χ' := Option.some.inj eq
        subst χ'
        intro b hb
        simp only [List.mem_append, List.mem_singleton] at hb
        rcases hb with pre | rfl
        · rw [stable χ u (earlier b pre).le, Function.update_of_ne (earlier b pre).ne]
          exact inv b pre
        · rw [stable χ u le_rfl, Function.update_self]
          exact sure _ (Alg.out_tries outO) u rfl
    · change ((Alg.tries (l.length+2) (trial a χ)).bind fun o => Alg.step [] (upd o)).prob
        gauss (· = none) ≤ _
      rw [Alg.prob_bind_step]
      have evt (o : Option (τ a)) : (upd o = none) = (o = none) := by cases o <;> simp [upd]
      simpa only [evt] using Alg.prob_tries (N := l.length+2) prob
  have initial : Good [] start := by simp [Good]
  have init : safe [] (some start) := by
    intro χ eq
    exact Option.some.inj eq ▸ initial
  have survives : alg.Abides answers (OnInstance D) (safe l) := by
    apply Alg.Abides.forEach safe init
    intro p a q o split inv
    cases o with
    | none =>
      change (pure none : Alg SamplingAndCoins (Option (∀ b, τ b))).Abides _ _ _
      exact ⟨by intro o out; simp [Alg.out_pure.mp out, safe], Alg.Asks.pure⟩
    | some χ => exact (advance p q a split χ (inv χ rfl) answers).1
  let reached (p : List α) (o : Option (∀ a, τ a)) := ∃ χ, o = some χ ∧ Good p χ
  have failure : Alg.pr (gauss.fn 0) alg (fun o => ¬ reached l o) ≤
      (l.map (fun _ => (1/2 : ℝ≥0∞)^(l.length+2))).sum := by
    apply Alg.prob_forEach_le reached (fun _ => (1/2 : ℝ≥0∞)^(l.length+2))
      (show reached [] (some start) from ⟨start,rfl,initial⟩)
    intro p a q o split inv
    obtain ⟨χ,rfl,hχ⟩ := inv
    obtain ⟨surv,fail⟩ := advance p q a split χ hχ gauss.ans
    refine (Alg.prob_mono ?_).trans fail
    rintro (_ | χ') out bad
    · rfl
    · exact (bad ⟨χ',rfl,surv.sure _ out χ' rfl⟩).elim
  refine ⟨⟨?_,survives.asks⟩, (Alg.prob_mono (fun o _ none => ?_)).trans (failure.trans ?_)⟩
  · intro _ out χ hlo a ha
    exact survives.sure _ out χ hlo a ((memList a).2 ha)
  · rintro ⟨χ,eq,_⟩
    rw [none] at eq
    contradiction
  · simpa only [List.map_const', List.sum_replicate, nsmul_eq_mul] using filteredRoundingLoop_budget l.length

end PrimeFiltration.OneField
