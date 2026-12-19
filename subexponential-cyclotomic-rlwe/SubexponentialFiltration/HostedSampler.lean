import SubexponentialFiltration.SamplerRepays
import QL.Machine.Recorded.Silence

namespace SubexponentialFiltration

open QL QL.Alg QL.Tape QL.Machine Crypto
open scoped ENNReal

set_option maxHeartbeats 2100000 in
theorem exists_hostedSampler {ι : Type} {sz K : ι → ℕ} {input : ι → List Word}
    {t : ι → Alg SamplerCalls (List Bool)}
    {s : Long.Source} {C : ℕ × ℕ} {level : ℕ → BinaryTree → ℕ}
    {guest : SamplerGuestInput → Alg runSig (Option BinaryTree)}
    (runs : ∀ p κ, Long.Runs s κ (enc p) (guest p) (budgetTime C 1 1 κ) {level κ QL.BinaryTree.nil})
    (ht : Feas (fed sz (fun _ => 0) input) (fun _ => samplerCallAnswers) fun p => t p.1)
    (hin : PBd (bare sz) fun i => (input i).length)
    (short : ∀ i q, (t i).Asked samplerCallAnswers q → (wordsOf q.1).length ≤ K i) :
    ∃ P : Prog Empty Empty, ∃ z, PBd (bare sz) z ∧ ∀ i,
      ∀ (ω : Type) (V : FnT (effSig noOracle) ω) τ (F : List Bool → ω → ℝ≥0∞) μ, V.Good ⊤ →
        Priced P [(input i).length] (input i) ⊤ V τ F μ
          ((z i : ℕ) * τ + (t i).wp
            ((samplerValue s.prog C (K i) V (τ*30)).price ((z i : ℕ) * τ)) ((z i : ℕ) * τ) F μ) := by
  obtain ⟨b,hb,le⟩ := ht.asks.of_ext (small_fed hin (PBd.const 0))
  let a i := 1100*(2*b i+1)
  have ha : PBd (bare sz) a := (PBd.const 1100).mul (((PBd.const 2).mul hb).add (.const 1))
  have paid i q (asked : (t i).Asked samplerCallAnswers q) : 1100*((seg (enc q)).length+1) ≤ a i := by
    have size : (enc q).size ≤ b i := by
      exact le i (unpack (input i),⟨0⟩) rfl q asked
    rw [length_seg]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left 2 size) _)
  obtain ⟨host,z,hz,drive⟩ := ht.exists_hosted (input := input) (L := fun _ => 0) hin (PBd.const 0) ha
    (serves_samplerServer (Γ := fed sz (fun _ => 0) input) (ok := fun p q => (t p.1).Asked samplerCallAnswers q))
    (fun _ q _ => samplerServer_sure q)
  refine ⟨host.prog (extDet s.prog),z,hz,fun i ω V τ F μ good => ?_⟩
  let X := (samplerOutside s.prog C (K i)).loud
  let V' := deaf V
  let L := budgetTime C 1 1 (K i)
  let O := X.worth V' (τ*30)
  obtain ⟨ρ,_,_,drive⟩ := drive i
  have calls : Serves (extDet s.prog).loud recordC V' τ O L ⊤ L :=
    (samplerOutside_lends runs (K i)).loud.serves looks_recordC (good_deaf good)
      (samplerOutside_time (A := s.prog)) (fun b q n _ => by push_cast; rw [mul_assoc]; exact le_rfl)
  have marks : Marks O := fun v f ν => (congrFun (val_deaf_each _ _) ν).le
  have goes := drive Empty Arity.empty (extDet s.prog).loud ω inferInstance V' O τ
    (samplerValue s.prog C (K i) V (τ*30)) F μ L L (input i)
    (good_deaf good) calls marks (samplerRepays good (short i) (paid i)) (lies_memOf _)
  rw [show [(input i).length, 0] = [(input i).length] ++ [0] from rfl, Prog.Store.start_append_zero] at goes
  exact (goes.priced (good_deaf good)).silence good

end SubexponentialFiltration
