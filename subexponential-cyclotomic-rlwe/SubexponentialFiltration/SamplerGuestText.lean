import SubexponentialFiltration.MeteredCompile
import QL.P01.Zero.Trusted.Self

namespace SubexponentialFiltration

open QL QL.Alg QL.Sampler QL.Common Crypto

/-- All fields needed by the two clocked runners. The third tag requests
fair bits, with the count in the clock field. -/
abbrev SamplerGuestInput := ℕ × List UnaryNumber × List Word × UnaryNumber × UnaryNumber

def samplerGuestQuery (p : SamplerGuestInput) : RunQuery :=
  ⟨p.2.1.map UnaryNumber.n,p.2.2.1,p.2.2.2.1.n,p.2.2.2.2.n⟩

def encodeGuestClock {m : ℕ} (a : Option (BitVec m × ℕ)) : QL.BinaryTree :=
  enc (a.map fun z => (z.1.toNat,z.2))

def encodeGuestCoins {n : ℕ} (a : Fin n → Bool) : QL.BinaryTree :=
  enc (List.ofFn a)

def samplerGuestText
    (t₀ t₁ : ∀ q, Alg runSig (clockSig.Answer q)) (u : ∀ n, Alg runSig (coinSig.Answer n))
    (p : SamplerGuestInput) : Alg runSig (Option BinaryTree) :=
  if p.1 = 0 then (t₀ (samplerGuestQuery p)).bind fun a => .pure (some (encodeGuestClock a))
  else if p.1 = 1 then (t₁ (samplerGuestQuery p)).bind fun a => .pure (some (encodeGuestClock a))
  else (u (samplerGuestQuery p).T).bind fun a => .pure (some (encodeGuestCoins a))

set_option maxHeartbeats 2500000 in
theorem samplerGuestText_prompt {A₀ A₁ : Prog Empty Empty} {t₀ t₁ u}
    (run₀ : Runner A₀ t₀) (run₁ : Runner A₁ t₁) (coins : QL.Coins u) :
    Long.Prompt (Ctx.of SamplerGuestInput) (samplerGuestText t₀ t₁ u) := by
  let Γ := Ctx.of SamplerGuestInput
  have inp : Poly Γ (fun i => i) := ⟨.inp,.sz⟩
  have query : Poly Γ samplerGuestQuery := inp.snd.of_enc fun i => by
    change enc i.2 = enc ((i.2.1.map UnaryNumber.n).map UnaryNumber.mk, i.2.2.1,
      UnaryNumber.mk i.2.2.2.1.n, UnaryNumber.mk i.2.2.2.2.n)
    congr 1
    rw [List.map_map]
    simp [Function.comp_def]
  have count : PolyU Γ (fun i => (samplerGuestQuery i).T) := inp.snd.snd.snd.fst
  have r₀ := run₀.served.call query fun _ => trivial
  have r₁ := run₁.served.call query fun _ => trivial
  have fair := coins.served.call (Γ := Γ) (q := fun i => (samplerGuestQuery i).T) (show PolyT Γ _ from count) fun _ => trivial
  have read₀ := r₀.map (f := fun _ a => some (encodeGuestClock a))
    ((Poly.option_map Poly.var (Poly.var.fst.bv_toNat.mk Poly.var.snd)).enc.some)
  have read₁ := r₁.map (f := fun _ a => some (encodeGuestClock a))
    ((Poly.option_map Poly.var (Poly.var.fst.bv_toNat.mk Poly.var.snd)).enc.some)
  have readCoins := fair.map (f := fun _ a => some (encodeGuestCoins a))
    (Poly.var.ofFn_fun.enc.some)
  unfold samplerGuestText
  exact Timed.ite (inp.fst.eq (.const 0)) (read₀.le Ctx.Le.refl.sub)
    (Timed.ite (inp.fst.weakenSub.eq (.const 1)) (read₁.le Ctx.Le.refl.sub.sub) (readCoins.le Ctx.Le.refl.sub.sub))

set_option maxHeartbeats 2100000 in
theorem samplerGuestText_machine {A₀ A₁ : Prog Empty Empty} {t₀ t₁ u}
    (run₀ : Runner A₀ t₀) (run₁ : Runner A₁ t₁) (coins : QL.Coins u) :
    ∃ᵈ (s : Long.Source) (C : ℕ × ℕ), ∃ level : ℕ → BinaryTree → ℕ, ∀ p : SamplerGuestInput, ∀ κ,
      Long.Runs s κ (enc p) (samplerGuestText t₀ t₁ u p) (budgetTime C 1 1 κ) {level κ QL.BinaryTree.nil} := by
  let Γ := budgeted (fun _ : SamplerGuestInput => 1) (fun _ => 1) enc
  have includes : Γ.Le (Ctx.of SamplerGuestInput) id := .of_sz .inp .two_of_two
  have bound := (samplerGuestText_prompt run₀ run₁ coins).le includes
  obtain ⟨s,C,level,run⟩ := bound.performs_self (e := fun _ => 4) 1 (fun _ => le_rfl) (QL.Poly.const 4)
    (fun _ => by decide) (fun _ => by decide) (key := fun _ => QL.BinaryTree.nil) (fun _ _ _ => rfl)
  exact ⟨s,C,level,run⟩

end SubexponentialFiltration
