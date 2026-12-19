/-
The specialized letter-interpreter proof adapts QL/Given/Programs/Clerk.lean.
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0. SPDX-License-Identifier: Apache-2.0
-/
import SubexponentialFiltration.SamplerDispatch

namespace SubexponentialFiltration

open QL QL.Alg QL.Common QL.Common.Letter QL.Sampler QL.ModuleLattices Crypto ProgramTable Machine

local instance : Common.Coins Programs := ⟨fun n => Alg.ask (S := Programs) (.inr n)⟩

private theorem metered_letter_asks {I α : Type} {O : I → Type}
    [Enc I] [∀ x, Enc (O x)] [Enc α] {s : ∀ x, ℕ → Alg Programs (Option (O x × ℕ))}
    {ok m P N} {x : α}
    (coin : ok (.inr 64)) (query : ∀ y left, (s y left).Asks timedProgramAnswers ok) :
    (served s m P x N).Asks timedProgramAnswers ok := by
  have calls : (forTotal (ar := oracleAndCoin (64 * 1)) pass m P
      [(wordsOf x).length] (wordsOf x) N).Asks ⊤ (Sum.elim (· = 64) ⊤) := by
    refine asks_forTotal ?_ P [(wordsOf x).length] (wordsOf x)
    rintro (_ | _ | ⟨⟨⟩⟩) q left _
    exacts [.bind (.ask rfl) fun _ _ => .pure, .bind (.ask trivial) fun _ _ => .pure]
  refine (asks_hosted (ans := ⊤) (I := ⊤)
    (fun _ _ _ _ _ _ _ _ => ⟨trivial,trivial⟩) trivial ?_).bind fun _ _ => .pure
  rintro (n | ⟨q,left⟩) ⟨sent,rest⟩ asked -
  · obtain rfl := calls _ asked
    exact .bind (.ask coin) fun _ _ => .pure
  rw [clerk]
  cases bit q
  swap
  · exact .pure
  refine .bind ?_ (by rintro (_ | _) - <;> exact .pure)
  cases rest
  swap
  · exact .pure
  dsimp only [Option.elim]
  cases (read sent : Option I)
  exacts [.pure,(query _ _).bind (by rintro (_ | _) - <;> exact .pure)]

theorem meteredSample_asks {e₀ e R I left} {ok : Programs.Query → Prop}
    (prep : ok (.inl (.inl (prepRun e₀ R I.key))))
    (draw : ∀ χ : AuxWord e₀ R I.key, ok (.inl (.inr (drawRun e₀ e R I χ.mat)))) :
    (meteredSample e₀ e R I left).Asks timedProgramAnswers ok := by
  have allowed := indexedPrep_sure (e₀ := e₀) (R := R) (k := I.key) (j := 0) (fuel := left/R-1)
    (P := fun X => ∃ χ : AuxWord e₀ R I.key, X = χ.mat) (ans := timedProgramAnswers) (by
      rintro o ⟨a, _, ea⟩ X mem
      have map : a.map (fun v : AuxWord e₀ R I.key × ℕ => v.1.mat) = o := (out_pure.1 ea).symm
      obtain ⟨w, _, rfl⟩ := Option.mem_map.1 (map.symm ▸ mem)
      exact ⟨w.1,rfl⟩)
  refine .bind (.firstSome fun j _ => .bind (.bind (.ask prep) fun _ _ => .pure) fun _ _ => .pure) ?_
  rintro (_ | ⟨x,j⟩) sees
  · exact .pure
  · obtain ⟨χ,rfl⟩ := (allowed _ sees _ rfl).1
    exact .bind (.bind (.ask (draw χ)) fun _ _ => .pure) fun _ _ => .pure

private theorem dialBound {Γ : Ctx} {q : Γ.ι → Programs.Query} (C : ℕ × ℕ)
    (p : Poly Γ fun i => samplerGuestPacket (q i)) :
    ∃ K, PBd Γ K ∧ ∀ i, (wordsOf (samplerDial C (q i)).1).length ≤ K i := by
  exact ⟨_, p.bitsOf.un_length.bd, fun i => length_wordsOf_le_bitSize (samplerGuestPacket (q i))⟩

set_option maxHeartbeats 2500000 in
theorem meteredFiltration_guestWidth {Γ : Ctx} {R B : Γ.ι → ℕ}
    (e₀ C : ℕ × ℕ) (e : ℕ) (hR : PolyU Γ R) (hB : PBd Γ B) :
    ∃ K, PBd Γ K ∧ ∀ (i : Γ.ι) {α : Type} [Enc α] (F : Tape.Source) (x : α) W N,
      (meteredFiltration e₀ e (R i) W N (B i) F x).Asks timedProgramAnswers
        fun q => (wordsOf (samplerDial C q).1).length ≤ K i := by
  let Δ := Γ.ext (fun _ => SamplingInstance) fun i I => bitSize I ≤ B i
  have input : Poly Δ fun p => p.2.1 := .var
  have small : Small Γ (fun _ => SamplingInstance) fun i I => bitSize I ≤ B i :=
    .of_le hB fun _ I h => (leafCount_le_length_bitsOf I).trans h
  let Θ := Δ.ext (fun p => GramAux p.2.1.key) fun p X => ∃ χ : AuxWord e₀ (R p.1) p.2.1.key, X = χ.mat
  have aux : Small Δ (fun p => GramAux p.2.1.key) fun p X =>
      ∃ χ : AuxWord e₀ (R p.1) p.2.1.key, X = χ.mat :=
    small_auxMat e₀ input.instance_key.leafCount hR.bd.weaken
  obtain ⟨P, hP, prep⟩ := dialBound (Γ := Δ) (q := fun p => .inl (.inl (prepRun e₀ (R p.1) p.2.1.key))) C
    (poly_guestClockPacket (poly_prepRun e₀ input.instance_key hR.weaken) 0)
  obtain ⟨D, hD, draw⟩ := dialBound (Γ := Θ) (q := fun p => .inl (.inr (drawRun e₀ e (R p.1.1) p.1.2.1 p.2.1))) C
    (poly_guestClockPacket (poly_drawRun e₀ e input.weaken Poly.var hR.weaken.weaken) 1)
  obtain ⟨P', hP', leP⟩ := hP.of_ext small
  obtain ⟨D', hD', leD⟩ := hD.of_ext aux
  obtain ⟨D'', hD'', leD'⟩ := hD'.of_ext small
  let coins := (wordsOf (samplerDial C (.inr 64)).1).length
  refine ⟨fun i => max coins (max (P' i) (D'' i)), (PBd.const coins).max (hP'.max hD''), ?_⟩
  intro i α inst F x W N
  unfold meteredFiltration
  refine metered_letter_asks (le_max_left ..) fun I left => ?_
  unfold guardedMeteredSample
  split
  · rename_i valid
    let p : Δ.ι := ⟨i,I,valid⟩
    refine meteredSample_asks ((prep p).trans ((leP i I valid).trans
      ((le_max_left (P' i) (D'' i)).trans (le_max_right coins _)))) ?_
    intro χ
    exact (draw ⟨p,χ.mat,χ,rfl⟩).trans ((leD p χ.mat ⟨χ,rfl⟩).trans
      ((leD' i I valid).trans ((le_max_right (P' i) (D'' i)).trans (le_max_right coins _))))
  · exact .pure

/-- The request width is polynomial in the local clock and input guard,
with no dependence on the main interpreter clock. -/
theorem meteredWidth_uniform (e₀ C : ℕ × ℕ) (e : ℕ) :
    ∃ c d : ℕ, ∀ (R B : ℕ) {α : Type} [Enc α] (F : Tape.Source) (x : α) W N,
      (meteredFiltration e₀ e R W N B F x).Asks timedProgramAnswers
        fun q => (wordsOf (samplerDial C q).1).length ≤ 2^c*(R+B+3)^d := by
  let Γ := Ctx.of (UnaryNumber × UnaryNumber)
  have inp : Poly Γ (fun i => i) := ⟨.inp,.sz⟩
  have hB : PolyU Γ (fun i => i.2.n) := inp.snd
  obtain ⟨K,hK,ok⟩ := meteredFiltration_guestWidth e₀ C e inp.fst hB.bd
  obtain ⟨⟨c,d⟩,bound⟩ := hK.exists_lt
  refine ⟨c,d,fun R B α _ F x W N q asked => (ok (⟨R⟩,⟨B⟩) F x W N q asked).trans ?_⟩
  refine (bound (⟨R⟩,⟨B⟩)).le.trans ?_
  have size : Γ.sz (⟨R⟩,⟨B⟩) = R+B+2 := by
    change leafCount (UnaryNumber.mk R,UnaryNumber.mk B) = _
    simp only [leafCount_prod,leafCount_un]
    omega
  rw [size]

end SubexponentialFiltration
