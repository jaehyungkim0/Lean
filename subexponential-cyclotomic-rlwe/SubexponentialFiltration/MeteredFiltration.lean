/-
The letter-host estimates use QL/P01/Zero/Total/Mean.lean.
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0. SPDX-License-Identifier: Apache-2.0
-/
import SubexponentialFiltration.ShortSamplerBudget

namespace SubexponentialFiltration

open QL QL.Alg QL.Sampler QL.ModuleLattices QL.Common.Letter Crypto
open scoped ENNReal
local instance : Common.Coins Programs := ⟨fun n => Alg.ask (S := Programs) (.inr n)⟩

/-- The classical interpreter answers an oversized query with failure
before it constructs a quantum runner request. -/
noncomputable def guardedMeteredSample (e₀ : ℕ × ℕ) (e R B : ℕ) (I : SamplingInstance) (left : ℕ) :
    Alg Programs (Option ((Fin I.D → ℤ) × ℕ)) :=
  if bitSize I ≤ B then meteredSample e₀ e R I left else .pure none

theorem guardedMeteredSample_timely (e₀ : ℕ × ℕ) (e R B : ℕ) (I : SamplingInstance) (left : ℕ)
    (ans : AllowedAnswers Programs) : (guardedMeteredSample e₀ e R B I left).Sure ans
      (fun out => ∀ a ∈ out, a.2 ≤ left) := by
  unfold guardedMeteredSample
  split
  · exact meteredSample_timely e₀ e R I left ans
  · exact .pure (by simp)

theorem guardedMeteredSample_brief (e₀ : ℕ × ℕ) (e R B : ℕ) (I : SamplingInstance) (left : ℕ)
    (ans : AllowedAnswers Programs) : (guardedMeteredSample e₀ e R B I left).Sure ans
      (fun out => ∀ a ∈ out, possible (samplers (wordCs e)) (.inr I) (some a.1)) := by
  unfold guardedMeteredSample
  split
  · exact meteredSample_brief e₀ e R I left ans
  · exact .pure (by simp)

noncomputable def meteredFiltration {α : Type} [Enc α] (e₀ : ℕ × ℕ) (e R W N B : ℕ)
    (F : Tape.Source) (x : α) : Alg Programs (Option (BitVec W × ℕ)) :=
  served (O := sampSig.Answer) (guardedMeteredSample e₀ e R B) W F.oracle x N

private theorem spokenBrief (cs : ℕ) :
    ∀ q, (ModuleLattices.spoken q).Sure (possible (samplers cs))
    (((IsBrief cs).add ⊤ : AllowedAnswers SamplingAndCoins) q)
  | .inl _ => by
    rintro _ ⟨_,⟨_,⟨μ,brief,rfl⟩,occurs⟩,rfl⟩
    obtain ⟨y,drawn,rfl⟩ := (PMF.mem_support_map_iff ..).1 occurs
    exact brief y drawn
  | .inr _ => fun _ _ => trivial

theorem meteredFiltration_sure {α β : Type} [Enc α] [Enc β] {x : α}
    {t : Alg SamplingAndCoins β} {good : β → Prop}
    {e₀ e R W N F D B T} (sample : Part3.Samples F.oracle (wordCs e) x t good D B T)
    (ans : AllowedAnswers Programs) :
    (meteredFiltration e₀ e R W N B F x).Sure ans
      (fun r => ∀ p ∈ r, ∃ y, t.Out ⊤ y ∧ (bitSize y < W → Says p.1 y)) := by
  unfold meteredFiltration
  exact (sure_served (ans := ans) (s := guardedMeteredSample e₀ e R B) (m := W) (N := N)
    (fun I left => guardedMeteredSample_brief e₀ e R B I left ans) sample.classical sample.executes).mono
    fun _ good p hp => (good p hp).imp fun _ => .imp_left fun out =>
      (out_subst.1 out).mono (fun _ _ _ => trivial)

theorem meteredFiltration_sure_short {α β : Type} [Enc α] [Enc β] {x : α}
    {t : Alg SamplingAndCoins β} {good : β → Prop}
    {e₀ e R W N F D B T} (sample : Part3.Samples F.oracle (wordCs e) x t good D B T)
    (ans : AllowedAnswers Programs) :
    (meteredFiltration e₀ e R W N B F x).Sure ans
      (fun r => ∀ p ∈ r, ∃ y, t.Out (baseAns (2*wordCs e)) y ∧ (bitSize y < W → Says p.1 y)) := by
  unfold meteredFiltration
  exact (sure_served (ans := ans) (s := guardedMeteredSample e₀ e R B) (m := W) (N := N)
    (fun I left => guardedMeteredSample_brief e₀ e R B I left ans) sample.classical sample.executes).mono
    fun _ good p hp => (good p hp).imp fun _ => .imp_left fun out =>
      by
        have brief := (out_subst.1 out).mono (fun q _ seen => spokenBrief (wordCs e) q _ seen)
        refine (mono_of_asked_both (t := t) (ans := (IsBrief (wordCs e)).add ⊤) ?_).1 _ brief
        rintro (I | k) asked _ a valid
        · exact sampAns_of_bitSize_le (valid (sample.calls _ asked).1 (sample.calls _ asked).2.1)
        · trivial

set_option maxHeartbeats 3800000 in
theorem meteredFiltration_mean {α β : Type} [Enc α] [Enc β] {x : α}
    {t : Alg SamplingAndCoins β} {good : β → Prop}
    {A₀ A₁ : Prog Empty Empty} {e₀ e R W N F D B C T} {Aux} {n : ℕ}
    (sample : Part3.Samples F.oracle (wordCs e) x t good D B T)
    (formats : Formats e₀ e C A₀ A₁ Aux) (steps : T ≤ n)
    (cap : 2*needBound e₀ C D B ≤ R) (pos : 0 < R) :
    (meteredFiltration e₀ e R W N B F x).wp ((programLaws A₀ A₁).fn 0) 0 (Machine.spent 1 N 0) ≤
      ((3+3*R)*n : ℕ) := by
  let ok (I : SamplingInstance) := I.Valid ∧ 1 ≤ I.D ∧ I.D ≤ D ∧ bitSize I ≤ B
  have calls : (t.subst ModuleLattices.spoken).Asks (possible (samplers (wordCs e))) (Sum.elim ⊤ ok) := by
    refine .subst_asked (fun q _ => spokenBrief (wordCs e) q) ?_
    rintro (I | k) asked
    exacts [.bind (.ask (sample.calls _ asked)) fun _ _ => .pure,.ask trivial]
  have vegas : Common.VegasByLetters F.oracle x (gaussians (wordCs e)) (bitSize · ^ wordCs e) n :=
    fun K speaks kept => ⟨(sample.steps K speaks kept).terminates,fun k =>
      ((sample.steps K speaks kept).steps k).trans (ENNReal.ofReal_le_natCast.2 steps)⟩
  have brief {I lim ν a} (law : ν ∈ PMF.map some '' gaussOn lim I) (occurs : some a ∈ ν.support) : lim I a := by
    obtain ⟨μ,law,rfl⟩ := law
    obtain ⟨_,drawn,⟨⟩⟩ := (PMF.mem_support_map_iff ..).1 occurs
    exact law.2 a drawn
  have need (I) (fine : ok I) : needOf e₀ C I ≤ needBound e₀ C D B := by
    have dim := fine.2.2.1
    have bits : leafCount I ≤ B := (leafCount_le_length_bitsOf I).trans fine.2.2.2
    have pow (c) : stepsOf c (leafCount I) ≤ stepsOf c B := Nat.pow_le_pow_left (Nat.mul_le_mul_left 8 bits) _
    exact (max_le_max (Nat.ceil_mono (IntLat.TT_mono C dim (by gcongr)))
      (Nat.mul_le_mul (pow _) (Nat.pow_le_pow_left (units_mono dim) _))).trans (Nat.le_succ _)
  have mean := wald_served (m := W) (N := N) (X := 3*R) (s := guardedMeteredSample e₀ e R B)
    (M := programLaws A₀ A₁) sample.begun calls vegas
    (fun I _ ⟨μ,law,same⟩ _ occurs => ⟨_,⟨μ,law.2,same⟩,occurs⟩)
    (fun I fine _ law _ occurs => brief law occurs fine.1 fine.2.1)
    (fun I => have ⟨μ,law⟩ := nonempty_gaussOn (cs := wordCs e) (by unfold wordCs csOf; omega) I
      ⟨_,⟨μ,⟨law.1,fun y drawn _ _ => law.2 y drawn⟩,rfl⟩,fun _ => brief ⟨μ,law,rfl⟩⟩)
    ?_ ?_
  · rw [Alg.mean_eq_wp] at mean
    unfold meteredFiltration
    refine (le_of_eq (congrArg _ (funext ?_))).trans (mean.trans_eq (by push_cast; rfl))
    rintro (_ | r) <;> simp [Machine.spent]
  · intro g
    rw [Alg.mean_eq_wp]
    change (Alg.ask (S := Programs) (.inr 64)).wp ((programLaws A₀ A₁).fn 0) 0 g ≤ _
    rw [Alg.wp_ask]
    refine (Laws.fn_le (p := 0) fun μ law => ?_).trans_eq (zero_add _)
    obtain rfl : μ = PMF.uniformOfFintype (Fin 64 → Bool) := law
    exact le_rfl
  · intro I fine left g
    rw [Alg.mean_eq_wp,guardedMeteredSample,ite_eq_left fine.2.2.2]
    refine (le_of_eq (congrArg _ (funext ?_))).trans
      (meteredSample_mean fine.1 (Nat.ne_zero_of_lt fine.2.1) formats (need I fine) cap pos left g)
    rintro (_ | r) <;> rfl

/-- Return the filtration spelled by the classical letter program.
The outer stop is an explicit failure. -/
noncomputable def meteredFiltrationRead {α : Type} [Enc α] (e₀ : ℕ × ℕ) (e R W N B : ℕ)
    (F : Tape.Source) (x : α) : Alg Programs (Option PrimeFiltration.OneField.PeriodFiltrationRows) :=
  (meteredFiltration e₀ e R W N B F x).andThen fun r => .pure (Common.said r.1)

set_option maxHeartbeats 2900000 in
theorem meteredFiltrationRead_correct {α : Type} [Enc α] {x : α}
    {t : Alg SamplingAndCoins PrimeFiltration.OneField.PeriodFiltrationRows}
    {good : PrimeFiltration.OneField.PeriodFiltrationRows → Prop} {e₀ e R W N B F D T}
    {A₀ A₁ : Prog Empty Empty} {Aux} {C n : ℕ}
    (sample : Part3.Samples F.oracle (wordCs e) x t ⊤ D B T)
    (formats : Formats e₀ e C A₀ A₁ Aux) (steps : T ≤ n)
    (cap : 2*needBound e₀ C D B ≤ R) (pos : 0 < R)
    (time : 3*((3+3*R)*n) ≤ N)
    (out : t.Sure ⊤ fun y => good y ∧ bitSize y < W) :
    let written := meteredFiltrationRead e₀ e R W N B F x
    written.Sure (programLaws A₀ A₁).ans (fun o => ∀ y ∈ o, good y) ∧
      written.prob (programLaws A₀ A₁) (· = none) ≤ 1/3 := by
  let L := programLaws A₀ A₁
  let host := meteredFiltration e₀ e R W N B F x
  have sure : host.Sure L.ans
      (fun r => ∀ p ∈ r, ∃ y, good y ∧ Says p.1 y) :=
    (meteredFiltration_sure sample L.ans).mono fun _ yes r hr => by
      obtain ⟨y,tr,write⟩ := yes r hr
      exact ⟨y,(out y tr).1,write (out y tr).2⟩
  have mean := meteredFiltration_mean (W := W) (N := N) sample formats steps cap pos
  have cut : host.prob L (· = none) ≤ 1/3 := by
    refine (prob_le_div (c := N+1) N.succ_pos (f := Machine.spent 1 N 0) ?_).trans
      (ENNReal.div_le_of_le_mul (mean.trans ?_))
    · rintro _ _ rfl
      simp [Machine.spent]
    · rw [mul_comm (1/3 : ℝ≥0∞),mul_one_div,ENNReal.le_div_iff_mul_le (by simp) (by simp)]
      exact_mod_cast (show ((3+3*R)*n)*3 ≤ N+1 by omega)
  refine ⟨?_,?_⟩
  · unfold meteredFiltrationRead
    refine Alg.Sure.bind sure ?_
    rintro (_ | r) checked
    · exact .pure (by simp)
    · refine .pure fun y mem => ?_
      obtain ⟨z,g,spelt⟩ := checked r rfl
      have eq := Common.said_eq_some.2 spelt
      exact (Option.some.inj (eq.symm.trans mem)).symm ▸ g
  · unfold meteredFiltrationRead Alg.andThen
    rw [Alg.prob_def,Alg.wp_bind]
    refine (wp_mono (L.good 0) ?_).trans cut
    rintro (_ | r) seen
    · simp
    · obtain ⟨z,_,spelt⟩ := sure _ seen r rfl
      have eq := Common.said_eq_some.2 spelt
      simp [eq]

end SubexponentialFiltration
