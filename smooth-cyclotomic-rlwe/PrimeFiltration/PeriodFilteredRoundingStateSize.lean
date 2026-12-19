import PrimeFiltration.PeriodFilteredRoundingStateBound
import PrimeFiltration.PeriodLatticeRoundingProgram
import PrimeFiltration.PeriodSamplerAnswerGrid

namespace PrimeFiltration.OneField
open QL

/-- The bounded numerator height and a fixed decoder denominator bound
the entire function family as an encoded object. -/
theorem filteredRoundingState_small {Γ : Ctx} {α : Γ.ι → Type}
    [∀ i, Enc (α i)] [∀ i, Enumeration (α i)]
    {n : Γ.ι → ℕ} {s : ∀ i, α i → ℕ}
    {d : ∀ i, α i → ℕ} {M : Γ.ι → ℚ}
    (ha : PolyEnum Γ α) (hn : PolyU Γ n)
    (hs : PolyU (Γ.all α) fun p => s p.1 p.2.1)
    (hd : Poly (Γ.all α) fun p => d p.1 p.2.1)
    (hM : Poly Γ M)
    (hdpos : ∀ i a, 0 < d i a) :
    Small Γ (fun i => (a : α i) → Fin (s i a) → Fin (n i) → ℚ) fun i x =>
      ∀ a j t, (x a j t).den ∣ d i a ∧ |x a j t| ≤ M i := by
  let Δ := Γ.all α
  have base : Small Δ (fun _ => ℚ) fun p q =>
      q.den ∣ d p.1 p.2.1 ∧ |q| ≤ M p.1 := by
    refine (Small.rat hd.un_size.bd hM.weaken.leafCount).mono ?_
    intro p q h
    exact ⟨(Nat.le_of_dvd (hdpos p.1 p.2.1) h.1).trans (Nat.lt_size_self _).le,
      h.2.trans ((le_abs_self _).trans (rat_abs_lt_two_pow_leafCount _).le)⟩
  exact Small.lam (P := fun i a (f : Fin (s i a) → Fin (n i) → ℚ) => ∀ j t, (f j t).den ∣ d i a ∧ |f j t| ≤ M i)
    ha (Small.finPi hs.bd (Small.finPi hn.bd.weaken base))

/-- Every accepted answer to the written attempt has the exact decoder
denominator and satisfies the exact written error test. -/
theorem writtenLatticeRoundingAlg_grid {n r k D : ℕ} (p : ℕ)
    (T : Fin n → Fin n → Fin n → ℚ) (E : Fin D → Fin r → Fin n → ℚ)
    (a G : Matrix (Fin r) (Fin r) (Fin n → ℚ)) (c : Fin r → Fin n → ℚ)
    (L : Fin k → Fin k → Fin r → ℚ) (cap : Matrix (Fin k) (Fin k) (Fin n → ℚ))
    (answers : AllowedAnswers SamplingAndCoins) :
    (writtenLatticeRoundingAlg p T E a G c L cap).Sure answers fun o => ∀ x ∈ o,
      (∀ j t, (x j t).den ∣ (periodLatticeAnswerMatrix T E).den) ∧ periodRoundingAccept T L cap c x := by
  intro opt out x get
  obtain ⟨y,_,hy⟩ := Alg.out_bind.mp out
  have e := (Alg.out_step.mp hy).symm.trans get
  change writtenLatticeRoundingOutput T E L cap c y = some x at e
  dsimp only [writtenLatticeRoundingOutput] at e
  split at e
  · rename_i ok
    have eq := Option.some.inj e
    subst x
    exact ⟨fun j t => periodLatticeAnswer_on_den T E y j t, ok⟩
  · contradiction

end PrimeFiltration.OneField
