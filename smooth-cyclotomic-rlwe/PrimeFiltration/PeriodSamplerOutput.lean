/-
The hosting proof is adapted from QL/P01/Zero/Total/Mean.lean.
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0. SPDX-License-Identifier: Apache-2.0
-/
import QL.P01.Zero.Total.Mean
import QL.P01.Zero.Total.Steps
import QL.P01.Sampler.Sizes
import QL.Close.Letters.Clerk.Asked

namespace QL.Sampler

open Alg Crypto Machine ModuleLattices Common.Letter
open RunQuery (IsLaw)

private def periodPrepared (e₀ : ℕ × ℕ) (R : ℕ) (A₀ A₁ : Prog Empty Empty)
    (k : GramKey) (X : GramAux k) : Prop :=
  ∃ (left : ℕ) (r : AuxWord e₀ R k × ℕ),
    (programLaws A₀ A₁).ans (.inl (.inl { prepRun e₀ R k with T := left })) (some r) ∧ X = r.1.mat

private abbrev periodStoreAns (e₀ : ℕ × ℕ) (R : ℕ) (A₀ A₁ : Prog Empty Empty) : AllowedAnswers Storing :=
  (programLaws A₀ A₁).ans.add (memAns (periodPrepared e₀ R A₀ A₁))

variable {e₀ : ℕ × ℕ} {e R left : ℕ} {A₀ A₁ : Prog Empty Empty}

private theorem periodRecall (k : GramKey) :
    (recall e₀ R k left).Abides (periodStoreAns e₀ R A₀ A₁)
      (memOk ⊤ (periodPrepared e₀ R A₀ A₁)) (∀ X ∈ ·, periodPrepared e₀ R A₀ A₁ k X.1) := by
  refine .ask trivial ?_
  rintro (_ | X) recalled
  · dsimp only [Option.elim]
    split
    · refine .ask trivial ?_
      rintro (_ | r) occurs
      · exact .pure nofun
      · exact .ask ⟨left, r, occurs, rfl⟩ fun _ _ => .pure (by rintro _ ⟨⟩; exact ⟨left, r, occurs, rfl⟩)
    · exact .pure nofun
  · exact .pure (by rintro _ ⟨⟩; exact recalled X rfl)

private theorem periodStored (I : SamplingInstance) :
    (storedWithin e₀ e R I left).Asks (periodStoreAns e₀ R A₀ A₁)
      (memOk ⊤ (periodPrepared e₀ R A₀ A₁)) := by
  refine .bind (periodRecall _).asks ?_
  rintro (_ | X) -
  · exact .pure
  · exact .step_bind (.bind (.ask trivial) (by rintro (_ | _) -; exacts [.pure, .step_bind .pure]))

private theorem periodDrawWord_size {I : SamplingInstance} (y : DrawWord e I) : bitSize (y.mat 0) ≤ bitSize I ^ wordCs e := by
  have vector : bitSize (y.mat 0) + 1 = 2 * leafCount (y.mat 0) := length_bitsOf _
  have whole : bitSize I + 1 = 2 * leafCount I := length_bitsOf I
  have parts : 3 ≤ leafCount I := (Nat.le_add_left ..).trans leafCount_b_add_le
  have short : leafCount (y.mat 0) ≤ bitSize I ^ csOf e :=
    (sampAns_drawWord e I y).trans (Nat.pow_le_pow_left (by omega) _)
  have twice : bitSize I ^ csOf e * 2 ≤ bitSize I ^ csOf e * bitSize I := Nat.mul_le_mul_left _ (by omega)
  rw [wordCs, pow_succ]
  omega

/-- The oracle is a sampling oracle for `c_s`. -/
private theorem periodStored_output {I : SamplingInstance} {ans} :
    (storedWithin e₀ e R I left).Sure ans (∀ a ∈ ·, possible (samplers (wordCs e)) (.inr I) (some a.1)) := by
  rintro _ ⟨_ | X, -, drawn⟩ _ rfl
  · cases drawn
  obtain ⟨_, -, _ | y, -, last⟩ := drawn
  · cases last
  obtain ⟨_, ⟨_, -, rfl⟩, ⟨⟩⟩ := last
  exact ⟨_, ⟨.pure (MatrixInMemory.mat y.1 0),
    fun z drawn _ _ => (PMF.mem_support_pure_iff ..).1 drawn ▸ periodDrawWord_size y.1,
    rfl⟩, by simp⟩

private theorem periodSpoken {cs : ℕ} :
    ∀ q, (ModuleLattices.spoken q).Sure (possible (samplers cs))
      (((IsBrief cs).add ⊤ : AllowedAnswers SamplingAndCoins) q)
  | .inl _ => by
    rintro _ ⟨_, ⟨_, ⟨μ, brief, rfl⟩, occurs⟩, rfl⟩
    obtain ⟨y, drawn, rfl⟩ := (PMF.mem_support_map_iff ..).1 occurs
    exact brief y drawn
  | .inr _ => fun _ _ => trivial

/-- Every returned result comes from a run with the same answer-size cap
used to certify the tree interpreter, even before comparing expected times. -/
theorem sure_total_bounded {α β : Type} [Enc α] [Enc β] {F : Prog (Adjoin (Adjoin Empty)) Empty}
    {N D B : ℕ} {x : α} {t : Alg SamplingAndCoins β} {good : β → Prop} {T : ℝ}
    (h : Part3.Samples F (wordCs e) x t good D B T)
    (calls : t.Asks (baseAns (2*wordCs e)) (OnInstance D)) :
    (total e₀ e R F x N).Sure (programLaws A₀ A₁).ans
      (∀ r ∈ ·, ∃ y, t.Out (baseAns (2*wordCs e)) y ∧ (bitSize y < R → Says r.1 y)) := by
  have sure := sure_served (ans := periodStoreAns e₀ R A₀ A₁) (s := storedWithin e₀ e R) (m := R) (N := N)
    (fun _ _ => periodStored_output) h.classical h.executes
  have speaks : ∀ q, t.Asked (baseAns (2*wordCs e)) q →
      (ModuleLattices.spoken q).Sure (possible (samplers (wordCs e))) (baseAns (2*wordCs e) q) := by
    rintro (I | k) asked y out
    · exact sampAns_of_bitSize_le (periodSpoken _ y out (calls _ asked).1 (calls _ asked).2.1)
    · trivial
  rintro _ ⟨_ | r, hosted, rfl⟩ _ same
  · cases same
  have ask : (served (O := sampSig.Answer) (storedWithin e₀ e R) R F x N).Asks
      (periodStoreAns e₀ R A₀ A₁) (memOk ⊤ (periodPrepared e₀ R A₀ A₁)) :=
    asks_served (fun _ => .ask trivial) fun I _ => periodStored I
  exact (sure _ (sure_hosted (serves_memHost ask) (List.forall_mem_nil _) _ hosted r rfl).1 _ same).imp
    fun _ => .imp_left fun out => (mono_of_asked speaks).1 _ (out_subst.1 out)

end QL.Sampler
