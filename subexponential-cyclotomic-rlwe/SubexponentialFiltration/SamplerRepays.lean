import SubexponentialFiltration.SamplerDispatch
import SubexponentialFiltration.SamplerOutsideLaw
import QL.Host.Stacks.Short

namespace SubexponentialFiltration

open QL QL.Alg QL.Tape QL.Machine Crypto Crypto.Comp ITree
open scoped ENNReal

abbrev samplerRaw (q : SamplerCalls.Query) : Raw := progCall true q

noncomputable def samplerValue {ω : Type} (A : Prog Empty Empty) (C : ℕ × ℕ) (K : ℕ)
    (V : FnT (effSig noOracle) ω) (τ : ℝ≥0∞) : FnT SamplerCalls ω :=
  fun q f μ =>
    let X := samplerOutside A C K
    τ * X.time true (samplerRaw q).2.2 (samplerRaw q).2.1 +
      val V (X.run true (samplerRaw q).2.2 (samplerRaw q).2.1)
        (fun ws ν => ⨅ _ : ws.length = (samplerRaw q).2.1, f (BinaryTree.parse (unpack ws).tail) ν) μ

theorem samplerRaw_ok {A : Prog Empty Empty} {C K q}
    (width : (wordsOf q.1).length ≤ K) :
    (samplerOutside A C K).ok true (samplerRaw q).2.2 (samplerRaw q).2.1 :=
  ⟨rfl, (wordsOf_eq q.1) ▸ width, q.1, rfl⟩

theorem samplerCallAnswers_parse (q : SamplerCalls.Query) (a : List Bool)
    (ha : a.length ≤ 64 * (samplerRaw q).2.1) :
    samplerCallAnswers q (BinaryTree.parse a.tail) := by
  have length := length_progCall true q
  have size := BinaryTree.size_parse_le a.tail
  rw [List.length_tail] at size
  unfold samplerCallAnswers
  unfold samplerRaw at ha
  omega

theorem samplerValue_good {ω : Type} {A : Prog Empty Empty} {C K V τ}
    (hV : (V : FnT (effSig noOracle) ω).Good ⊤) : (samplerValue A C K V τ).Good samplerCallAnswers := by
  refine .of_apply fun q f f' c le μ => ?_
  unfold samplerValue
  rw [add_left_comm c]
  refine add_le_add_right (val_le hV ?_ μ) _
  intro es ws path ν
  simp only [ENNReal.add_iInf]
  refine iInf_mono fun len => le _ (samplerCallAnswers_parse q _ ?_) ν
  rw [length_unpack, len]

theorem samplerServer_sure (q : SamplerCalls.Query) :
    (samplerServer q).Sure samplerRawAnswers (samplerCallAnswers q) := by
  unfold samplerServer shortCall
  intro y out
  obtain ⟨a, allowed, reply⟩ := out_bind.1 out
  exact out_charge.1 reply ▸ samplerCallAnswers_parse q a allowed.1.le

set_option maxHeartbeats 1900000 in
theorem samplerRepays {ω β : Type} [Marking (ω → ℝ≥0∞)]
    {A : Prog Empty Empty} {C K V τ a x₀} {t : Alg SamplerCalls β}
    (hV : (V : FnT (effSig noOracle) ω).Good ⊤)
    (short : ∀ q, t.Asked samplerCallAnswers q → (wordsOf q.1).length ≤ K)
    (paid : ∀ q, t.Asked samplerCallAnswers q → 1100 * ((seg (enc q)).length + 1) ≤ a) :
    Repays ((samplerOutside A C K).loud.worth (deaf V) τ) x₀ samplerCallAnswers t
      samplerServer samplerRawAnswers a (samplerValue A C K V τ) := by
  let X := (samplerOutside A C K).loud
  let V' := deaf V
  let O := X.worth V' τ
  let P : SamplerCalls.Query → Raw → Prop := fun _ _ => True
  let E := calledIf O x₀ P ⊤
  have good := X.good_worth (good_deaf hV) τ
  refine ⟨samplerValue_good hV, ⟨E, good_calledIf good, le_calledIf good, ?_⟩⟩
  intro x hx q asked f μ
  have ok := samplerRaw_ok (A := A) (C := C) (short q asked)
  have length := length_progCall true q
  let g (a : List Bool) (ν : ω) := f (BinaryTree.parse a.tail) ν
  have expand := @wp_shortCall ω SamplerCalls.Query x inferInstance QL.BinaryTree E q (samplerRaw q) (fun a => BinaryTree.parse a.tail) f μ
  change (samplerServer q).wp (E.price x) x f μ = _ at expand
  rw [expand]
  have boundVal : val V' (X.run true (samplerRaw q).2.2 (samplerRaw q).2.1)
        (fun ws ν => ⨅ _ : ws.length = (samplerRaw q).2.1, x + g (unpack ws) ν) μ ≤
      x + val V' (X.run true (samplerRaw q).2.2 (samplerRaw q).2.1)
        (fun ws ν => ⨅ _ : ws.length = (samplerRaw q).2.1, g (unpack ws) ν) μ :=
    val_le (good_deaf hV) (fun _ _ _ _ => by rw [ENNReal.add_iInf]) μ
  have overhead : 2 + (1 + 64*(samplerRaw q).2.1 + (samplerRaw q).2.2.length) ≤ a * ((SigBig.q q).length + 1) := by
    refine (Nat.le_trans ?_ (paid q asked)).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
    rw [length_seg]
    unfold samplerRaw
    change _ + _ + 2 = 2 * (enc q).size at length
    omega
  change x + E (q,samplerRaw q) (fun a ν => x + g a ν) μ ≤ _
  unfold E calledIf called
  rw [iInf_pos trivial]
  simp only [iInf_pos (show (⊤ : SamplerCalls.Query → List Bool → Prop) q _ from trivial)]
  change x + (x₀ * (1 + 64*(samplerRaw q).2.1 + (samplerRaw q).2.2.length : ℕ) +
    (⨅ _ : X.ok true (samplerRaw q).2.2 (samplerRaw q).2.1,
      τ * X.time true (samplerRaw q).2.2 (samplerRaw q).2.1 +
        val V' (X.run true (samplerRaw q).2.2 (samplerRaw q).2.1)
          (fun ws ν => ⨅ _ : ws.length = (samplerRaw q).2.1, x + g (unpack ws) ν) μ)) ≤ _
  rw [iInf_pos (show X.ok true (samplerRaw q).2.2 (samplerRaw q).2.1 from ok)]
  refine (add_le_add le_rfl (add_le_add le_rfl (add_le_add le_rfl boundVal))).trans ?_
  have eqVal : val V' (X.run true (samplerRaw q).2.2 (samplerRaw q).2.1)
        (fun ws ν => ⨅ _ : ws.length = (samplerRaw q).2.1, g (unpack ws) ν) μ =
      val V ((samplerOutside A C K).run true (samplerRaw q).2.2 (samplerRaw q).2.1)
        (fun ws ν => ⨅ _ : ws.length = (samplerRaw q).2.1, g (unpack ws) ν) μ :=
    congrFun (val_deaf_heard _ _) μ
  rw [eqVal]
  unfold samplerValue
  have time : X.time true (samplerRaw q).2.2 (samplerRaw q).2.1 =
      (samplerOutside A C K).time true (samplerRaw q).2.2 (samplerRaw q).2.1 := rfl
  rw [time]
  unfold g
  have pay : x + x₀ * (1 + 64 * (samplerRaw q).2.1 + (samplerRaw q).2.2.length : ℕ) + x ≤
      (a * ((SigBig.q q).length + 1) : ℕ) * x := by
    refine le_trans (b := x + x * (1 + 64 * (samplerRaw q).2.1 + (samplerRaw q).2.2.length : ℕ) + x) ?_ ?_
    · gcongr
    · calc
        _ = (2 + (1 + 64 * (samplerRaw q).2.1 + (samplerRaw q).2.2.length) : ℕ) * x := by push_cast; ring
        _ ≤ _ := by gcongr
  exact (le_of_eq (by abel)).trans (add_le_add pay le_rfl)

end SubexponentialFiltration
