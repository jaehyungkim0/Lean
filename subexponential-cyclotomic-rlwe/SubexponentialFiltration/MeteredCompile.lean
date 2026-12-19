/-
Format decoders and small-answer lemmas adapted from QL/P01/Zero/Total/Time.lean.
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0. SPDX-License-Identifier: Apache-2.0
-/
import SubexponentialFiltration.MeteredFiltration
import SubexponentialFiltration.ValueGridCost
import QL.Given.Programs.Clerk
import QL.Data.Sizes.Total

namespace SubexponentialFiltration

open QL QL.Alg QL.Sampler QL.ModuleLattices QL.Common Crypto

local instance : Common.Coins Programs := ⟨fun n => Alg.ask (S := Programs) (.inr n)⟩

/-- The instance of dimension `D` that is read off a tree. -/
private def instanceOf (D : ℕ) (v : BinaryTree) : SamplingInstance :=
  ⟨D, dec v.hd, dec v.tl.hd, dec v.tl.tl.hd, dec v.tl.tl.tl⟩

/-- The dimension is the number of rows of the Gram matrix. -/
private instance : Dec SamplingInstance := ⟨fun v => instanceOf v.hd.items.length v, fun ⟨D, b, S, c, e⟩ => by
  have rows : (enc b).items.length = D := by
    rw [show enc b = enc ((Enumeration.list : List (Fin D)).map fun i => (⟨i, b i⟩ : Σ _, Fin D → ℤ)) from rfl,
      BinaryTree.items_enc, List.length_map, List.length_map]
    exact Enumeration.card_fin D
  change instanceOf (enc b).items.length (enc (b, S, c, e)) = _
  rw [rows]
  simp [instanceOf]⟩

private theorem polyDec_instance {Γ : Ctx} : PolyDec Γ fun _ => SamplingInstance :=
  have tree : Poly (Γ.ext (fun _ => BinaryTree) fun _ _ => True) fun p => p.2.1 := .var
  have rows := PolyEnum.fin tree.val_hd.val_items.un_length
  .samplingInstance ((PolyDec.matrix rows rows .int).app tree.val_hd)
    ((PolyDec.matrix rows rows .rat).app tree.val_tl.val_hd) ((PolyDec.pi rows .rat).app tree.val_tl.val_tl.val_hd)
    (PolyDec.bool.app tree.val_tl.val_tl.val_tl)

/-- An execution takes no more steps than it is given. -/
abbrev timedProgramAnswers : AllowedAnswers Programs :=
  (AllowedAnswers.add (S := clockSig) (S' := clockSig) (fun q o => ∀ z ∈ o, z.2 ≤ q.T) fun q o =>
    ∀ z ∈ o, z.2 ≤ q.T).add ⊤

private theorem small_clock :
    Small (@Ctx.of clockSig.Query ⟨InterfaceCode.q⟩) clockSig.Answer fun q o => ∀ z ∈ o, z.2 ≤ q.T :=
  have hq : Poly (Ctx.of RunQuery) fun q => (q.ps.map UnaryNumber.mk, q.input, UnaryNumber.mk q.T,
      UnaryNumber.mk q.m) := ⟨.inp, .sz⟩
  have steps : PolyU (Ctx.of RunQuery) fun q => q.T := hq.snd.snd.fst
  have width : PolyU (Ctx.of RunQuery) fun q => q.m := hq.snd.snd.snd
  ((Small.bitVec width.bd).prod (.nat_le steps.toPoly)).option.mono fun _ _ le z e => ⟨trivial, le z e⟩

private theorem small_coin : Small (@Ctx.of coinSig.Query ⟨InterfaceCode.q⟩) coinSig.Answer ⊤ :=
  have count : PolyU (@Ctx.of coinSig.Query ⟨InterfaceCode.q⟩) fun n => n := ⟨.inp, .sz⟩
  (Small.pi (.fin count) .all_bool).mono fun _ _ _ _ => trivial

/-- Short answers to two kinds of queries. -/
private theorem small_add {S S' : Interface} [InterfaceCode S] [InterfaceCode S'] {ans : AllowedAnswers S}
    {ans' : AllowedAnswers S'} (h : Small (@Ctx.of S.Query ⟨InterfaceCode.q⟩) S.Answer ans)
    (h' : Small (@Ctx.of S'.Query ⟨InterfaceCode.q⟩) S'.Answer ans') :
    Small (@Ctx.of (S ⊞ S').Query ⟨InterfaceCode.q⟩) (S ⊞ S').Answer (ans.add ans') := by
  let _ : Enc S.Query := ⟨InterfaceCode.q⟩
  let _ : Enc S'.Query := ⟨InterfaceCode.q⟩
  let Γ := @Ctx.of (S ⊞ S').Query ⟨InterfaceCode.q⟩
  obtain ⟨_, bound, short⟩ := h.via (Δ := Γ.ext (fun _ => S.Query) fun q y => q = .inl y) (·.2.1) .var
  obtain ⟨_, bound', short'⟩ := h'.via (Δ := Γ.ext (fun _ => S'.Query) fun q y => q = .inr y) (·.2.1) .var
  obtain ⟨_, bound, le⟩ := bound.of_ext (.of_le .sz (by rintro _ y rfl; exact Nat.le_add_left ..))
  obtain ⟨_, bound', le'⟩ := bound'.of_ext (.of_le .sz (by rintro _ y rfl; exact Nat.le_add_left ..))
  refine .of_le (bound.max bound') ?_
  rintro (q | q) a ok
  exacts [le_max_of_le_left ((short ⟨_, q, rfl⟩ a ok).trans (le _ q rfl)),
    le_max_of_le_right ((short' ⟨_, q, rfl⟩ a ok).trans (le' _ q rfl))]

private theorem small_timely : Small (@Ctx.of Programs.Query ⟨InterfaceCode.q⟩) Programs.Answer timedProgramAnswers :=
  small_add (small_add small_clock small_clock) small_coin


set_option maxHeartbeats 2700000 in
private theorem brisk_shortPrep {Γ : Ctx} {k : Γ.ι → GramKey} {R : Γ.ι → ℕ}
    (e₀ : ℕ × ℕ) (key : Poly Γ k) (cap : PolyU Γ R) :
    Brisk Γ (fun _ => timedProgramAnswers) (fun i => shortPrep e₀ (R i) (k i)) := by
  unfold shortPrep
  have run := poly_prepRun e₀ key cap
  refine .bind (.ask ((PolyT.const _).cons ((PolyT.const _).cons run))
    (small_clock.via _ run.leafCount)) (.pure ?_)
  exact .option_map Poly.var (poly_auxMat e₀ key.weaken⁺ cap.weaken⁺ Poly.var.fst)

set_option maxHeartbeats 2700000 in
private theorem brisk_shortDraw {Γ : Ctx} {I : Γ.ι → SamplingInstance} {R : Γ.ι → ℕ}
    {X : ∀ i, GramAux (I i).key} (e₀ : ℕ × ℕ) (e : ℕ) (input : Poly Γ I) (cap : PolyU Γ R)
    (hx : Poly Γ X) :
    Brisk Γ (fun _ => timedProgramAnswers) (fun i => shortDraw e₀ e (R i) (I i) (X i)) := by
  unfold shortDraw
  have run := poly_drawRun e₀ e input hx cap
  refine .bind (.ask ((PolyT.const _).cons ((PolyT.const _).cons run))
    (small_clock.via _ run.leafCount)) (.pure ?_)
  exact .option_map Poly.var (poly_drawRow e input.weaken⁺ Poly.var.fst)

private theorem firstSome_brisk {Γ : Ctx} {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)]
    {ans : ∀ i, AllowedAnswers (S i)} {α β : Γ.ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (β i)]
    {indices : ∀ i, List (α i)} {trial : ∀ i, α i → Alg (S i) (Option (β i))}
    (hi : Poly Γ indices)
    (h : Brisk (Γ.ext α (fun i a => a ∈ indices i)) (fun i => ans i.1) (fun i => trial i.1 i.2.1)) :
    Brisk Γ ans fun i => Alg.firstSome (indices i) (trial i) := by
  refine Feas.bind (Feas.forEachUntil (fun _ _ (_ : Unit) => True) (fun _ => trivial)
    (fun _ _ _ _ _ _ _ _ _ => trivial) Small.unit hi Poly.unit (Feas.bind ?_ (Feas.pure ?_))) (Feas.pure ?_)
  · refine Feas.feed (f := trial) h Ctx.Le.refl.ext
      (.resize_small (.fst .var) (Small.mem hi).weaken ?_) ?_ <;>
      rintro ⟨_, _, _, _, e, -⟩ <;> simp [e]
  · exact Poly.option_elim Poly.var (.inl .unit) (.inr .var)
  · exact (Poly.sumCases (f := fun _ _ => none) (g := fun _ => some) .var .none (.some .var)).congr
      fun ⟨_, r, _⟩ => by cases r <;> rfl

set_option maxHeartbeats 4000000 in
theorem brisk_meteredSample {Γ : Ctx} {I : Γ.ι → SamplingInstance} {R B left : Γ.ι → ℕ}
    (e₀ : ℕ × ℕ) (e : ℕ) (input : Poly Γ I) (cap : PolyU Γ R) (size : Poly Γ B) (time : PolyU Γ left) :
    Brisk Γ (fun _ => timedProgramAnswers)
      (fun i => guardedMeteredSample e₀ e (R i) (B i) (I i) (left i)) := by
  let count i := left i / R i - 1
  have hcount : PolyU Γ count := (time.un_div cap.toPoly).un_sub (.un_const 1)
  let indices i := List.range' 0 (count i)
  have hind : Poly Γ indices := Poly.list_range' (.const 0) hcount
  have prep := brisk_shortPrep e₀ input.instance_key cap
  have indexed : Brisk Γ (fun _ => timedProgramAnswers)
      (fun i => indexedPrep e₀ (R i) (I i).key 0 (count i)) := by
    unfold indexedPrep
    apply firstSome_brisk hind
    apply prep.weaken.bind
    exact .pure (Poly.option_map Poly.var (Poly.var.mk Poly.var.weaken.weaken))
  unfold guardedMeteredSample
  refine .ite (input.un_bitSize.toPoly.nat_le size) ?_ (.pure .none)
  let Γ' := Γ.sub fun i => bitSize (I i) ≤ B i
  let Δ := Γ'.ext (fun i => GramAux (I i.1).key × ℕ) fun i a =>
    (indexedPrep e₀ (R i.1) (I i.1).key 0 (count i.1)).Out timedProgramAnswers (some a)
  have stored : Poly Δ (fun p => p.2.1) := Poly.var
  have charge : Poly Δ (fun p => (p.2.1.2+2)*R p.1.1) :=
    (stored.snd.nat_add (.const 2)).nat_mul cap.toPoly.weakenSub.weaken
  unfold meteredSample
  refine indexed.weakenSub.andThen ((brisk_shortDraw e₀ e input.weakenSub.weaken cap.weakenSub.weaken stored.fst).bind (.pure ?_))
  exact .option_map Poly.var (Poly.var.mk charge.weaken.weaken)

set_option maxHeartbeats 4200000 in
theorem brisk_meteredFiltration {Γ : Ctx} {α : Type} [Enc α] {x : Γ.ι → α} {R W N B : Γ.ι → ℕ}
    (e₀ : ℕ × ℕ) (e : ℕ) (F : Tape.Source) (given : Poly Γ x)
    (localCap : PolyU Γ R) (output : PolyU Γ W) (totalCap : PolyU Γ N) (inputCap : Poly Γ B) :
    Brisk Γ (fun _ => timedProgramAnswers)
      (fun i => meteredFiltration e₀ e (R i) (W i) (N i) (B i) F (x i)) := by
  have count : PolyU (Γ.all fun _ => UnaryNumber) fun p => p.2.1.n := .var
  exact Letter.brisk_served polyDec_instance
    (.ask (S := fun _ => Programs) (q := fun p : (Γ.all fun _ => UnaryNumber).ι => .inr p.2.1.n)
      ((PolyT.const _).cons count) (small_coin.via _ count.leafCount))
    (brisk_meteredSample e₀ e Poly.var.fst localCap.weaken inputCap.weaken
      (.of_bd Poly.var.snd (totalCap.bd.weaken.of_le fun p => p.2.2)))
    (F.classical_oracleWith _) given output totalCap fun i I left => guardedMeteredSample_timely e₀ e (R i) (B i) I left timedProgramAnswers

end SubexponentialFiltration
