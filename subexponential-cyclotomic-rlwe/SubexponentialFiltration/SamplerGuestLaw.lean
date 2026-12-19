import SubexponentialFiltration.SamplerGuestCodec
import SubexponentialFiltration.GuestOutputLaw

namespace SubexponentialFiltration

open QL QL.Alg QL.Common QL.Sampler Crypto
open scoped ENNReal

theorem coins_outLaw {u : ∀ n, Alg runSig (coinSig.Answer n)} (coins : QL.Coins u) (n : ℕ) :
    (u n).OutLaw (fairBits n) := by
  classical
  obtain ⟨J, read, run, _⟩ := coins.follows n
  let μ := J.law.map fun l => fun i : Fin n => (read l).getD i false
  have law : (u n).OutLaw μ := by
    rw [run]
    simpa only [μ, PMF.map_comp, Function.comp_def] using
      (J.outLaw_run read).map (fun l => fun i : Fin n => l.getD i false)
  have exactLaw : μ = fairBits n := by
    symm
    apply PMF.eq_of_le
    intro a
    have value := coins.refines.wp n trivial (fun b => if b = a then 1 else 0)
    rw [law.wp] at value
    change (∑' b, μ b * (if b = a then 1 else 0)) ≤
      0 + (⨆ ν ∈ ({fairBits n} : Set (PMF (Fin n → Bool))),
        ∑' b, ν b * (if b = a then 1 else 0)) at value
    rw [iSup_singleton, zero_add] at value
    simp only [mul_ite, mul_one, mul_zero, tsum_ite_eq] at value
    exact value
  exact exactLaw ▸ law

theorem samplerGuestText_law {A₀ A₁ : Prog Empty Empty} {t₀ t₁ u}
    (run₀ : Runner A₀ t₀) (run₁ : Runner A₁ t₁) (coins : QL.Coins u)
    (q : Programs.Query) :
    ∃ μ ∈ programLaws A₀ A₁ q,
      (samplerGuestText t₀ t₁ u (samplerGuestPacket q)).OutLaw
        (μ.map (fun a => some (writeGuestAnswer q a))) ∧
      ∀ a ∈ μ.support, timedProgramAnswers q a := by
  rcases q with ((q|q)|n)
  · obtain ⟨μ, law, physical⟩ := run₀.law q
    refine ⟨μ, physical, ?_, ?_⟩
    · show (samplerGuestText t₀ t₁ u (guestClockPacket 0 q)).OutLaw _
      unfold samplerGuestText
      rw [ite_eq_left (show (guestClockPacket 0 q).1 = 0 from rfl), guestClockPacket_query]
      exact law.map _
    · rintro (_ | ⟨y,j⟩) occurs _ mem
      · cases mem
      · obtain rfl := Option.some.inj mem
        exact physical.le_T occurs
  · obtain ⟨μ, law, physical⟩ := run₁.law q
    refine ⟨μ, physical, ?_, ?_⟩
    · show (samplerGuestText t₀ t₁ u (guestClockPacket 1 q)).OutLaw _
      unfold samplerGuestText
      rw [ite_eq_right (show (guestClockPacket 1 q).1 ≠ 0 by change (1 : ℕ) ≠ 0; decide),
        ite_eq_left (show (guestClockPacket 1 q).1 = 1 from rfl), guestClockPacket_query]
      exact law.map _
    · rintro (_ | ⟨y,j⟩) occurs _ mem
      · cases mem
      · obtain rfl := Option.some.inj mem
        exact physical.le_T occurs
  · refine ⟨_, rfl, ?_, fun _ _ => trivial⟩
    change (if (2 : ℕ) = 0 then _ else if (2 : ℕ) = 1 then _ else
      (u n).bind fun a => .pure (some (encodeGuestCoins a))).OutLaw
        ((fairBits n).map fun a => some (encodeGuestCoins a))
    rw [ite_eq_right (by decide : (2 : ℕ) ≠ 0), ite_eq_right (by decide : (2 : ℕ) ≠ 1)]
    exact (coins_outLaw coins n).map _

end SubexponentialFiltration
