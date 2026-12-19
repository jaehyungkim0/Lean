import PrimeFiltration.PeriodRankOneWrittenTrial
import QL.Text.Alg.Ask.Sampling
import QL.Text.Alg.Loops.Attempts
import QL.Run.Short.Lists

namespace PrimeFiltration.RankOne
open QL
open scoped ENNReal

/-- One oracle call followed by the polynomial written acceptance test. -/
noncomputable def periodRootAlg {n : ℕ} (p : ℕ) (T : Fin n → Fin n → Fin n → ℚ)
    (E : Matrix (Fin n) (Fin n) ℚ) (h a : Fin n → ℚ) (s : ℚ) :
    Alg SamplingAndCoins (Option ((Fin n → ℚ) × ℚ)) :=
  (sample (periodRootQuery p T E h a s)).bind fun y =>
    Alg.step [] (periodRootOutput p T E h s y)

theorem periodRootAlg_feas {Γ : Ctx} {p n : Γ.ι → ℕ} {s : Γ.ι → ℚ} (cs : ℕ)
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {E : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℚ} {h a : ∀ i, Fin (n i) → ℚ}
    (hp : Poly Γ p) (hn : PolyU Γ n) (hT : Poly Γ T) (hE : Poly Γ E)
    (hh : Poly Γ h) (ha : Poly Γ a) (hs : Poly Γ s) :
    Feas Γ (fun _ => baseAns cs) fun i => periodRootAlg (p i) (T i) (E i) (h i) (a i) (s i) := by
  unfold periodRootAlg
  exact (Feas.sample (cs := cs) (periodRootQuery_poly hp hn hT hE hh ha hs)).bind
    (Feas.step [] (periodRootOutput_poly hp.weaken hn.weaken hT.weaken hE.weaken hh.weaken hs.weaken Poly.var))

theorem periodRootAlg_out {n : ℕ} (p : ℕ) (T : Fin n → Fin n → Fin n → ℚ)
    (E : Matrix (Fin n) (Fin n) ℚ) (h a : Fin n → ℚ) (s : ℚ)
    (answers : AllowedAnswers SamplingAndCoins) :
    (periodRootAlg p T E h a s).Sure answers fun ans => ∃ y, periodRootOutput p T E h s y = ans := by
  intro ans out
  obtain ⟨y, _, hy⟩ := Alg.out_bind.mp out
  exact ⟨y, (Alg.out_step.mp hy).symm⟩

theorem periodRootAlg_asks {n : ℕ} (p : ℕ) (T : Fin n → Fin n → Fin n → ℚ)
    (E : Matrix (Fin n) (Fin n) ℚ) (h a : Fin n → ℚ) (s : ℚ)
    (answers : AllowedAnswers SamplingAndCoins) (valid : (periodRootQuery p T E h a s).Valid) (hn : 1 ≤ n) :
    (periodRootAlg p T E h a s).Asks answers (OnInstance n) :=
  (asks_sample ⟨valid,hn,le_rfl⟩).bind fun _ _ => Alg.Asks.step

theorem periodRootAlg_reject {n : ℕ} (p : ℕ) (T : Fin n → Fin n → Fin n → ℚ)
    (E : Matrix (Fin n) (Fin n) ℚ) (h a : Fin n → ℚ) (s : ℚ)
    (valid : (periodRootQuery p T E h a s).Valid)
    (bound : ∀ μ : PMF (Fin n → ℤ), (periodRootQuery p T E h a s).Close μ →
      μ.prob {y | periodRootOutput p T E h s y = none} ≤ 1/2) :
    (periodRootAlg p T E h a s).prob gauss (· = none) ≤ 1/2 := by
  change (sample (periodRootQuery p T E h a s)).prob gauss
    (fun y => periodRootOutput p T E h s y = none) ≤ 1/2
  refine (Alg.prob_ask_le (L := gauss) (q := Sum.inl (periodRootQuery p T E h a s)) (r := 1/2)
    (P := fun y => periodRootOutput p T E h s y = none) fun μ hμ => bound μ (hμ.1 valid)).trans_eq ?_
  rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat, one_div]

end PrimeFiltration.RankOne
