import QL.Run.Short.Subst
import QL.Run.Short.Refine

/-! The substitution proofs below adapt the Apache-licensed QL proofs
from QL.Run.Short.Sim.Stacks, QL.Run.Short.Sim.Plain and QL.Run.Short.Subst,
copyright 2026 Anthropic, PBC. Eventfulness is needed only on reached queries. -/

open scoped ENNReal

namespace QL

open QL.BinaryTree Alg

namespace Tape.SimA

variable {space : Space} {S S' : Interface} [InterfaceCode S] {_ : SigBig S} [InterfaceCode S'] {_ : SigBig S'}
  {α β : Type} [Enc α] [Enc β] {ans ans₁ : AllowedAnswers S} {ans' : AllowedAnswers S'} {c c' d x x' : BinaryTree}
  {σ : St} {w w' K K' L L' Z Z' m s z : ℕ} {H H' : ℕ∞} {st : α → St} {t : Alg S α}

theorem subst_asked {h : ∀ q : S.Query, Alg S' (S.Answer q)} {D : BinaryTree → BinaryTree} {u : ℕ}
    (ht : SimA ans c x σ w H' st t K L Z) (hc : ∀ κ k, Steps s (κ ⫶ x') (c' ⫶ k) (D κ ⫶ x) (c ⫶ k)) (hK : s + K < K')
    (hL : L ≤ L') (hZ : s + Z + u ≤ Z') (hH : H' ≤ H) (sure : ∀ q, t.Asked ans q → (h q).Sure ans' (ans q))
    (event : ∀ q, t.Asked ans q → (h q).Event)
    (hD : ∀ ω (W : World ω) κ E ρ, Fn.Good E ans' → w ≤ W.width → H ≤ W.height → Answers W κ E ρ H →
      ∀ q, t.Asked ans q → ∀ n k (τ : St) μ,
      W.Room (InterfaceCode.q q) (D κ ⫶ k) (16 * u + ρ) → (τ.put 0 (SigBig.q q)).Le H' →
      L * W.τ + W.T n (InterfaceCode.q q) (D κ ⫶ k) (τ.put 0 (SigBig.q q)) μ ≤
        wp[W] (h q) (E.price (L' * W.τ)) (L' * W.τ) (fun a => W.T n (enc a) k (τ.put 0 (SigBig.a q a))) μ) :
    SimA ans' c' x' σ w H st (t.subst h) K' L' Z' := fun _ W κ E ρ hE ew eH hA n k μ r => by
  replace hL : (L : ℝ≥0∞) * W.τ ≤ L' * W.τ := by gcongr
  by_cases top : (L : ℝ≥0∞) * W.τ = ⊤
  · have step : W.τ = ⊤ := (ENNReal.mul_eq_top.1 top).elim (·.2) (by simp)
    exact le_top.trans_eq (by rw [step, ENNReal.mul_top (Nat.cast_ne_zero.2 (by omega)), top_add])
  have := ht _ W (D κ) (fun q f μ => ⨅ _ : t.Asked ans q, wp[W] (h q) (E.price (L' * W.τ)) (L' * W.τ) f μ - L * W.τ)
    (16 * u + ρ) ⟨fun q f g c e μ => ?_⟩ ew (hH.trans eH)
    (fun q n k τ μ r le =>
      le_iInf fun o => ENNReal.le_sub_of_add_le_left top (hD _ W κ E ρ hE ew eH hA q o n k τ μ r le))
    n k μ (r.steps (hc κ k) (by omega))
  · grw [W.steps (hc κ k) r (by omega), this, ← add_assoc, ← add_mul, ← Nat.cast_add, hK.le, wp_subst]
    refine add_le_add_right (wp_mono_fn ((hE.price _).subst h) hL (fun q o f μ => ?_) μ) _
    exact (add_le_add_right (iInf_le _ ((mono_of_asked sure).2 q o)) _).trans
      (add_tsub_cancel_of_le (hL.trans ((event q ((mono_of_asked sure).2 q o)).le_wp_apply μ))).le
  · by_cases o : t.Asked ans q <;> simp only [Payoff.add_apply, o, iInf_pos, iInf_false, add_top, le_top]
    exact (tsub_le_tsub_right (wp_le_add (hE.price _) (fun a ha => e a (sure q o a ha)) μ) _).trans add_tsub_le_assoc

end Tape.SimA

namespace SimY

open Tape

variable {S : Interface} [InterfaceCode S] {α : Type} [Enc α]
variable {space : Space} {S' : Interface} [InterfaceCode S'] {σ : Type} [Enc σ] {ans : AllowedAnswers S}
  {ans' : AllowedAnswers S'} {c c' d x x' : BinaryTree} {t : Alg S α} {K K' L L' Z Z' s z : ℕ}


theorem subst_asked {h : ∀ q : S.Query, Alg S' (S.Answer q)} {D : BinaryTree → BinaryTree} {u : ℕ}
    (ht : SimY ans c x t K L Z) (hc : ∀ κ k, Steps s (κ ⫶ x') (c' ⫶ k) (D κ ⫶ x) (c ⫶ k)) (hK : s + K < K')
    (hL : L ≤ L') (hZ : s + Z + u ≤ Z')
    (sure : ∀ q, t.Asked ans q → (h q).Sure ans' (ans q)) (event : ∀ q, t.Asked ans q → (h q).Event)
    (hD : ∀ ω (W : Tape.World ω) κ E ρ, Fn.Good E ans' → ⊤ ≤ W.height → W.Answers κ E ρ → ∀ q, t.Asked ans q →
      ∀ n k σ μ, W.Room (InterfaceCode.q q) (D κ ⫶ k) (16 * u + ρ) → L * W.τ + W.T n (InterfaceCode.q q) (D κ ⫶ k) σ μ ≤
        wp[W] (h q) (E.price (L' * W.τ)) (L' * W.τ) (fun a => W.T n (enc a) k σ) μ) :
    SimY ans' c' x' (t.subst h) K' L' Z' :=
  SimA.subst_asked ht hc hK hL hZ le_rfl sure event fun ω W κ E ρ hE _ hH hκ q o n k σ μ r _ => by
    simpa only [SigBig.q, SigBig.a, St.put_nil] using hD ω W κ E ρ hE hH (answers_none.1 hκ) q o n k σ μ r

end SimY

namespace Feas

variable {Γ : Ctx} {S S' : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] [∀ i, InterfaceCode (S' i)] {β : Γ.ι → Type}
  [∀ i, Enc (β i)] {ans : ∀ i, AllowedAnswers (S i)} {ans' : ∀ i, AllowedAnswers (S' i)} {t : ∀ i, Alg (S i) (β i)}
  {pace : Pace} {space : Space}

/-- The bounds of a text in the situations with a small query do not depend on the query. -/
private theorem uniform {P : ∀ i, (S' i).Query → Prop} {h : ∀ i, ∀ q : (S' i).Query, Alg (S i) ((S' i).Answer q)}
    (hh : Feas (Γ.query S' P) (fun p => ans p.1) fun p => h p.1 p.2.1)
    (small : Γ.Bdd fun i K => ∀ q, P i q → (InterfaceCode.q q).size ≤ K) :
    ∃ᵈ d, ∃ M Y A E, PBd Γ M ∧ PBd Γ Y ∧ PBd Γ A ∧ PBd Γ E ∧ ∀ i q, P i q →
      SimZ (ans i) d (Γ.inp i ⫶ InterfaceCode.q q) (h i q) (M i) (Y i) ∧
      ((h i q).Asks (ans i) fun q' => (InterfaceCode.q q').size ≤ A i) ∧
      (pace.timed → (h i q).events (.on (ans i)) ≤ E i) := by
  obtain ⟨d, _, _, hK, hZ, sim⟩ := hh.simZ
  obtain ⟨M, hM, steps⟩ := hK.of_ext small
  obtain ⟨Y, hY, space⟩ := hZ.of_ext small
  obtain ⟨A, hA, short⟩ := hh.asks.of_ext small
  obtain ⟨E, hE, few⟩ := hh.timely.of_ext small
  exact ⟨d, M, Y, A, E, hM, hY, hA, hE, fun i q hq =>
    ⟨(sim ⟨i, q, hq⟩).mono (steps i q hq) (space i q hq), short i q hq, few i q hq⟩⟩

theorem subst_asked {h : ∀ i, ∀ q : (S i).Query, Alg (S' i) ((S i).Answer q)} (ht : Feas Γ ans t)
    (hh : Feas (Γ.query S fun i q => (t i).Asked (ans i) q) (fun p => ans' p.1) fun p => h p.1 p.2.1)
    (sure : ∀ i q, (t i).Asked (ans i) q → (h i q).Sure (ans' i) (ans i q)) (event : ∀ i q, (t i).Asked (ans i) q → (h i q).Event) :
    Feas Γ ans' fun i => (t i).subst (h i) := by
  obtain ⟨c, K, L, Z, hK, hL, hZ, sim⟩ := ht.simY
  obtain ⟨_, hE, few⟩ := ht.timely
  obtain ⟨d, M, Y, A, F, hM, hY, hA, hF, serve⟩ :=
    uniform hh ht.asks
  obtain ⟨b, s, hs, build⟩ : ConstTime fun v => call v.hd v.tl d ⫶ v.tl := by build
  have program i : SimY (ans' i) (comp b c) (Γ.inp i) ((t i).subst (h i)) (K i + (s + 11)) (L i + 11 + (M i + M i))
      (Z i + (s + 11) + Y i) := by
    refine (sim i).subst_asked (D := fun κ => call κ (Γ.inp i) d) (u := 10 + Y i)
      (fun κ => (build (κ ⫶ _)).andThen c) (by omega) (by omega) (by omega) (sure i) (event i)
      fun _ W κ E ρ hE hH hA q o n k τ μ room => ?_
    have run := SimY.run (serve i q o).1 hE hH hA n k τ μ (room.steps (steps_call ..) (by omega))
    grw [W.steps (steps_call ..) room (by omega) n τ μ, run, ← add_assoc, ← add_assoc]
    refine ((event i q o).add_wp_le_apply hE μ).trans (wp_price_mono_apply hE ?_ μ)
    simp only [← add_mul, ← Nat.cast_add]
    exact mul_le_mul_left (Nat.cast_le.2 (by omega)) _
  have records : SmallRecords Γ ans' fun i => (t i).subst (h i) := (ht.records.or (hh.records.of_asked ht.asks)).mono
    fun i => Notes.subst_asked (fun _ => .inl) (sure i) fun q o _ noted => .inr ⟨q, o, noted⟩
  refine paced (intro (hK.add ((hs _).add (.const _))) ((hL.add (.const _)).add (hM.add hM))
    ((hZ.add ((hs _).add (.const _))).add hY) program
    (ht.small.mono fun i => Sure.subst_asked (fun _ => id) (sure i)) hA
    (fun i => .subst_asked (sure i) fun q o => (serve i q o).2.1) records)
    ⟨_, (hF.add (.const 1)).mul hE, fun i timed => ?_⟩
  push_cast
  grw [events_subst_le (sure i) fun q o => (serve i q o).2.2 timed, few i timed]

end Feas

end QL
