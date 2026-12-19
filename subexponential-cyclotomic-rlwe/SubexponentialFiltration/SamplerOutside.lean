import SubexponentialFiltration.SamplerGuestText
import SubexponentialFiltration.QuantumGuest

namespace SubexponentialFiltration

open QL QL.Common QL.Machine QL.Tape Crypto Crypto.Comp ITree
open scoped ENNReal

/-- The host's view of a short sampler guest. Its input and output are
classical words. Its budget is computed from that call's input alone. -/
noncomputable def samplerOutside (A : Prog Empty Empty) (C : ℕ × ℕ) (K : ℕ) : Outside noOracle where
  run _ q n :=
    let input := pack q
    (A.outputWords noOracle [input.length] 0 (budgetTime C 1 1 input.length) n input).map List.ofFn
  ok b q _ := b = true ∧ (pack q).length ≤ K ∧ ∃ p : SamplerGuestInput, q = (enc p).prefixCode
  time _ q _ := budgetTime C 1 1 (pack q).length

theorem samplerOutside_time {A : Prog Empty Empty} {C : ℕ × ℕ} {K : ℕ} :
    ∀ b q n, (samplerOutside A C K).ok b q n →
      (samplerOutside A C K).time b q n ≤ budgetTime C 1 1 K := by
  rintro b q n ⟨_,bound,_⟩
  change budgetTime C 1 1 (pack q).length ≤ budgetTime C 1 1 K
  unfold budgetTime
  gcongr

theorem samplerOutside_length (A : Prog Empty Empty) (C : ℕ × ℕ) (K : ℕ)
    (b : Bool) (q : List Bool) (n : ℕ) {es ws}
    (path : ((samplerOutside A C K).run b q n).Path es ws) : ws.length = n := by
  obtain ⟨a,_,rfl⟩ := ITree.path_map.mp path
  exact List.length_ofFn

variable {s : Long.Source} {C : ℕ × ℕ} {level : ℕ → QL.BinaryTree → ℕ}
  {t : SamplerGuestInput → Alg runSig (Option QL.BinaryTree)}
  (runs : ∀ p κ, Long.Runs s κ (enc p) (t p) (budgetTime C 1 1 κ) {level κ QL.BinaryTree.nil})
include runs

theorem samplerOutside_halts {K} {b q n} (ok : (samplerOutside s.prog C K).ok b q n) :
    HaltsOn s.prog [(pack q).length] (pack q) (budgetTime C 1 1 (pack q).length) ∧
    QubitsOn s.prog [(pack q).length] (pack q) (budgetTime C 1 1 K) := by
  have budget := samplerOutside_time b q n ok
  obtain ⟨_,_,p,rfl⟩ := ok
  have given := gives_wordsOf p
  rw [← wordsOf_eq] at *
  obtain ⟨space,stops⟩ := (runs p (wordsOf p).length).halts (wordsOf p) rfl given.begins
  exact ⟨stops,space.mono (Nat.cast_le.2 budget)⟩

theorem samplerOutside_lends (K : ℕ) :
    Lends (extDet s.prog) (samplerOutside s.prog C K) (budgetTime C 1 1 K) := by
  refine lendsClosedQuantum fun b q n ok => ⟨ok.1,?_⟩
  exact (quantumReturns_of_halts (samplerOutside_halts runs ok).1 n).mono (fun _ _ _ h =>
    ⟨h.1,h.2.1,h.2.2.trans (Nat.add_le_add_right (samplerOutside_time _ _ _ ok) _)⟩)

theorem samplerOutside_qubits {K b q n} (ok : (samplerOutside s.prog C K).ok b q n) :
    QubitsWithin (budgetTime C 1 1 K : ℕ) 0 ((samplerOutside s.prog C K).run b q n) := by
  have size := qubitsOn_iff.1 (samplerOutside_halts runs ok).2 (budgetTime C 1 1 (pack q).length)
  exact qubitsWithin_map.2 (qubitsWithin_map.2 size)

end SubexponentialFiltration
