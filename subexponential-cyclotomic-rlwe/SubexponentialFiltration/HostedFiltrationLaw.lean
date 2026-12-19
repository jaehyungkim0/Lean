import SubexponentialFiltration.HostedSampler
import SubexponentialFiltration.SamplerValuation
import SubexponentialFiltration.MeteredOutput

namespace SubexponentialFiltration

open QL QL.Alg QL.Sampler QL.Tape Crypto
open scoped ENNReal

section
variable {t : Alg Programs (List Bool)} {s : Long.Source} {C : ℕ × ℕ} {K z U : ℕ}

private theorem dispatchedGood {ω : Type} {V : FnT (effSig noOracle) ω} (good : V.Good ⊤) (τ x : ℝ≥0∞) :
    Fn.Good (fun q : Programs.Query =>
      (samplerDispatch C q).wp ((samplerValue s.prog C K V τ).price x) x) timedProgramAnswers :=
  ((samplerValue_good (A := s.prog) (C := C) (K := K) (τ := τ) good).price x |>.subst
    (samplerDispatch C)).mono fun q a => samplerDispatch_sure C q a

theorem meteredHost_worst (few : t.events (.on timedProgramAnswers) ≤ U)
    (width : t.Asks timedProgramAnswers fun q => (wordsOf (samplerDial C q).1).length ≤ K) :
    (t.subst (samplerDispatch C)).wp
      ((samplerValue s.prog C K (worst noOracle) 30).price z) z (fun _ _ => 0) () ≤
      ((z+30*budgetTime C 1 1 K+1)*U : ℕ) := by
  rw [wp_subst]
  refine (wp_le_underState (inv := fun _ : Unit => True)
    (L := (Laws.on timedProgramAnswers).fn (fun _ => (z+30*budgetTime C 1 1 K : ℕ)))
    (g := fun _ => 0) (dispatchedGood good_worst 30 z) ?_ (fun _ _ _ _ => le_rfl) trivial).trans ?_
  · intro q asked v f le μ _
    cases μ
    exact samplerDispatch_worst q (width q asked) (fun a h => le a h () trivial)
  · have le := wp_le_mul_events (t := t) (L := Laws.on timedProgramAnswers)
      (τ' := z) (p' := fun _ => (z+30*budgetTime C 1 1 K : ℕ))
      (c := (z+30*budgetTime C 1 1 K+1 : ℕ))
      (Nat.cast_le.2 (by omega)) (fun _ _ => Nat.cast_le.2 (by omega))
    exact le.trans ((mul_le_mul_right few _).trans_eq (Nat.cast_mul ..).symm)

theorem meteredHost_tall {level : ℕ → QL.BinaryTree → ℕ} {guest : SamplerGuestInput → Alg runSig (Option BinaryTree)}
    (runs : ∀ p κ, Long.Runs s κ (enc p) (guest p) (budgetTime C 1 1 κ) {level κ QL.BinaryTree.nil})
    (width : t.Asks timedProgramAnswers fun q => (wordsOf (samplerDial C q).1).length ≤ K) :
    (t.subst (samplerDispatch C)).wp
      (samplerValue s.prog C K (tall noOracle (budgetTime C 1 1 K)) 0) 0 (fun _ _ => 0) 0 ≤ 0 := by
  rw [wp_subst]
  have all := dispatchedGood (s := s) (C := C) (K := K) (level_tall (N := (budgetTime C 1 1 K : ℕ))).good 0 0
  have good : Fn.Good (fun q : Programs.Query =>
      (samplerDispatch C q).wp (samplerValue s.prog C K (tall noOracle (budgetTime C 1 1 K)) 0) 0)
        timedProgramAnswers := by
    simpa only [Fn.price_zero] using all
  refine (wp_le_underState (inv := (· = (0 : ℕ))) (μ := 0) (t := t) (τ := 0)
    (L := (Laws.on timedProgramAnswers).fn 0) (g := fun _ => 0) good
    ?_ (fun _ _ _ _ => le_rfl) rfl).trans wp_zero.le
  rintro q asked v f le μ rfl
  exact samplerDispatch_tall runs q (width q asked) (fun a h => le a h 0 rfl)

theorem meteredHost_drawn {A₀ A₁ : Prog Empty Empty} {t₀ t₁ u}
    (run₀ : Runner A₀ t₀) (run₁ : Runner A₁ t₁) (coins : QL.Coins u)
    {level : ℕ → QL.BinaryTree → ℕ} (runs : ∀ p κ, Long.Runs s κ (enc p) (samplerGuestText t₀ t₁ u p)
      (budgetTime C 1 1 κ) {level κ QL.BinaryTree.nil}) (f : List Bool → ℝ≥0∞) :
    (t.subst (samplerDispatch C)).wp
      (samplerValue s.prog C K (drawn emptyLaw) 0) 0
      (fun l _ => f l) (Seen.start _ 0) ≤
      t.wp ((programLaws A₀ A₁).fn 0) 0 f := by
  rw [wp_subst]
  have all := dispatchedGood (s := s) (C := C) (K := K) (good_drawn (K := emptyLaw)) 0 0
  have good : Fn.Good (fun q : Programs.Query =>
      (samplerDispatch C q).wp (samplerValue s.prog C K (drawn emptyLaw) 0) 0) timedProgramAnswers := by
    simpa only [Fn.price_zero] using all
  exact wp_le_underState (inv := fun μ : Seen Arity.empty => μ.2.1 = 0) (μ := Seen.start _ 0) (τ := 0) (t := t) (f := fun l _ => f l) (g := f) good
    (fun q _ _ _ le => samplerDispatch_drawn run₀ run₁ coins runs K q le)
    (fun _ _ _ _ => le_rfl) rfl
end

end SubexponentialFiltration
