/-
Adapted from QL/P01/Zero/Trusted/Finder.lean.
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0. SPDX-License-Identifier: Apache-2.0
-/
import QL.P01.Zero.Trusted.Finder
import QL.Run.Texts.Records
import QL.Close.Vegas.Exists

namespace SubexponentialFiltration

open QL QL.ModuleLattices QL.Alg QL.Common QL.Tape Real
open scoped ENNReal

section
variable {cs : ℕ} {I : SamplingInstance}

/-- The answers for which the tree programs are made. -/
private def heard (cs : ℕ) : AllowedAnswers (askSig sampSig.Query sampSig.Answer) :=
  fun I o => ∃ y ∈ o, sampAns (2 * cs) I y

private theorem sure_spoken : ∀ q, (spoken q).Sure (AllowedAnswers.add ⊤ (heard cs)) (baseAns (2 * cs) q)
  | .inl _ => by
    rintro _ ⟨_, ⟨y, rfl, short⟩, rfl⟩
    exact short
  | .inr _ => fun _ _ => trivial

variable {α : Type} {t : Alg SamplingAndCoins α} {D z : ℕ} (calls : t.Asks (baseAns (2 * cs)) (OnInstanceOf D z))
include calls

private theorem asked_spoken (asked : (t.subst spoken).Asked (AllowedAnswers.add ⊤ (heard cs)) (.inr I)) :
    OnInstanceOf D z (.inl I) := by
  refine Asks.subst_asked (ok' := Sum.elim ⊤ fun I => OnInstanceOf D z (.inl I)) (fun q _ => sure_spoken q) ?_ _ asked
  rintro (I | n) asked
  exacts [.bind (.ask (calls _ asked)) fun _ _ => .pure, .ask trivial]

private theorem allowed {L : Laws sampSig} (brief : ∀ I, L I ⊆ Laws.on (IsBrief cs) I) :
    AllowedAsk (fun _ => heard cs) (t.subst spoken) fun I => PMF.map some '' L I := by
  rintro _ I asked _ ⟨μ, mem, rfl⟩ o possible -
  obtain ⟨y, drawn, rfl⟩ := (PMF.mem_support_map_iff ..).1 possible
  have valid := asked_spoken calls asked
  exact ⟨y, rfl, sampAns_of_bitSize_le (brief I mem y drawn valid.1 valid.2.1)⟩

private theorem events_spoken :
    (t.subst spoken).events (Laws.fair.add (S' := askSig _ _) (gaussians cs)) ≤ t.events (gaussBits (2 * cs)) := by
  refine (wp_subst ..).trans_le (wp_mono_fn (good_gaussBits _ _) le_rfl ?_)
  rintro (I | n) asked f
  · refine add_le_add_right (iSup₂_le ?_) _
    rintro _ ⟨μ, mem, rfl⟩
    have valid := calls _ asked
    exact (PMF.tsum_map_mul ..).trans_le (le_iSup₂_of_le μ
      ⟨mem.1, fun y drawn => sampAns_of_bitSize_le (mem.2 y drawn valid.1 valid.2.1)⟩ le_rfl)
  · rfl

private theorem asks_brief : t.Asks ((IsBrief cs).add ⊤) (OnInstanceOf D z) := fun q asked => by
  refine calls q ((mono_of_asked ?_).2 q asked)
  rintro (I | n) asked y brief
  exacts [sampAns_of_bitSize_le (brief (calls _ asked).1 (calls _ asked).2.1), trivial]

end

/-- The calls as messages take polynomial time. -/
private theorem feas_spoken {Γ : Ctx} {cs m : Γ.ι → ℕ} {P : Γ.ι → SamplingAndCoins.Query → Prop} (hm : PBd Γ m)
    (short : ∀ i I, P i (.inl I) → leafCount I ^ (2 * cs i) ≤ m i) :
    Feas (Γ.query (fun _ => SamplingAndCoins) P) (fun p => AllowedAnswers.add ⊤ (heard (cs p.1))) fun p =>
      spoken p.2.1 := by
  refine .query_add (S := fun _ => sampSig) (S' := fun _ => coinSig) (h := fun _ => spoken)
    (ans := fun i => AllowedAnswers.add ⊤ (heard (cs i))) ?_
    (.inl (t := fun p => .ask (S := coinSig) _) (.coin (@Poly.var _ _ (fun _ => ⟨InterfaceCode.q (S := coinSig)⟩) _)))
  let Δ := Γ.ext (fun _ => SamplingInstance) fun i I => P i (.inl I)
  have posed : Poly Δ fun p => p.2.1 := .var
  have dimension := posed.instance_b.enum_of_matrix
  refine .bind (.ask ((PolyT.const _).cons posed) (.of_le ((PBd.const 2).add hm.weaken) ?_)) (.pure ?_)
  · rintro p _ ⟨y, rfl, brief⟩
    exact Nat.add_le_add_left (le_trans brief (short _ _ p.2.2)) 2
  · exact by poly


set_option maxHeartbeats 2700000 in
/-- Compile a feasible Gaussian-oracle text after the sampler precision is fixed.
The syntactic feasibility budget controls the overhead per event, independently
of the expected number of events. The bit-width bound is kept separately. -/
theorem samplesFromFeas {ι α β : Type} [Enc α] [Enc β] (cs : ℕ)
    {x : ι → α} {t : ι → Alg SamplingAndCoins β} {U D z E : ι → ℕ}
    (wide : ∀ i, z i ^ (2*cs) ≤ U i)
    (feas : Feas (untoldCtx (fun p : ι × ℕ => U p.1 + p.2) (fun p => x p.1))
      (fun _ => baseAns (2*cs)) (fun p => t p.1))
    (calls : ∀ i, (t i).Asks (baseAns (2*cs)) (OnInstanceOf (D i) (z i)))
    (events : ∀ i, (t i).events (gaussBits (2*cs)) ≤ E i) :
    ∃ᵈ (F : Tape.Source) (d : ℕ), ∀ i,
      Part3.Samples F.oracle cs (x i) (t i) ⊤ (D i) (2*z i)
        ((E i + 1) * (bitSize (x i) + U i + (2*z i)^cs + 2)^d : ℕ) := by
  let Γ := untoldCtx (fun p : ι × ℕ => U p.1 + p.2) (fun p => x p.1)
  have size : PBd Γ fun p => U p.1 := pbd_untold.of_le fun _ => Nat.le_add_right ..
  have room (p : Γ.ι) I (asked : (t p.1).Asked (baseAns (2*cs)) (.inl I)) :
      leafCount I ^ (2*cs) ≤ U p.1 :=
    (Nat.pow_le_pow_left ((calls p.1 _ asked).2.2.2) _).trans (wide p.1)
  have txt : Feas Γ (fun _ => AllowedAnswers.add ⊤ (heard cs)) fun p => (t p.1).subst spoken :=
    feas.subst (feas_spoken (Γ := Γ) (cs := fun _ => cs) size room)
      (fun _ q _ => sure_spoken q) (by rintro _ (_ | _) <;> trivial)
  obtain ⟨s, closes⟩ := exists_gambler (u := fun i _ => U i) (x := x)
    (t := fun i => (t i).subst spoken) (ans := fun _ _ => heard cs) txt
    (.pi Poly.var.instance_b.enum_of_matrix .int)
  refine ⟨s.1, s.2, fun i => ?_⟩
  have written {I} (posed : OnInstanceOf (D i) (z i) (.inl I)) :
      bitSize I ≤ 2*z i := (length_bitsOf_le I).trans (Nat.mul_le_mul_left 2 posed.2.2.2)
  have answers I (asked : ((t i).subst spoken).Asked (AllowedAnswers.add ⊤ (heard cs)) (.inr I)) :
      bitSize I ^ cs ≤ (2*z i)^cs := Nat.pow_le_pow_left (written (asked_spoken (calls i) asked)) cs
  obtain ⟨executes,begun,_⟩ := closes i _ (allowed (calls i) fun _ => le_rfl)
  refine ⟨s.1.classical_oracleWith _, executes, begun, (fun _ _ => trivial),
    (asks_brief (calls i)).mono ?_, fun K speaks kept => ?_⟩
  · rintro (I | _) posed
    exacts [⟨posed.1, posed.2.1, posed.2.2.1, written posed⟩, trivial]
  · have run := ((closes i _ (allowed (calls i) fun _ _ mem => mem.2)).2.2 _ _ answers).vegas _
      (by finiteness) ((events_spoken (calls i)).trans (events i)) K speaks kept
    refine ⟨run.terminates, fun T => (run.steps T).trans_eq ?_⟩
    rw [ENNReal.ofReal_natCast]
    push_cast
    rfl

end SubexponentialFiltration
