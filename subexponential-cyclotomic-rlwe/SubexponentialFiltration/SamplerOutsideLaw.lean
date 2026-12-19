import SubexponentialFiltration.GuestExpectation
import SubexponentialFiltration.SamplerGuestLaw
import SubexponentialFiltration.SamplerOutside

namespace SubexponentialFiltration

open QL QL.Alg QL.Common QL.Machine QL.Sampler QL.Tape Crypto Crypto.Comp ITree
open scoped ENNReal

def parseGuestReply (q : Programs.Query) (l : List Bool) : Programs.Answer q :=
  readGuestAnswer q (BinaryTree.parse l.tail)

theorem parseGuestReply_of_said {q : Programs.Query} {m : ℕ} {r : BitVec m}
    {v : BinaryTree} (said : Common.said r = some v) :
    parseGuestReply q (bitList r) = readGuestAnswer q v := by
  obtain ⟨tail, e⟩ := Common.prefix_of_reading said
  change readGuestAnswer q (BinaryTree.parse (bitList r).tail) = _
  rw [← e]
  change readGuestAnswer q (BinaryTree.parse (v.prefixCode ++ tail)) = _
  rw [BinaryTree.parse_prefixCode_append]

set_option maxHeartbeats 2000000 in
theorem samplerOutside_expectation {A₀ A₁ : Prog Empty Empty} {t₀ t₁ u}
    (run₀ : Runner A₀ t₀) (run₁ : Runner A₁ t₁) (coins : QL.Coins u)
    {s : Long.Source} {C : ℕ × ℕ} {level : ℕ → BinaryTree → ℕ}
    (runs : ∀ p κ, Long.Runs s κ (enc p) (samplerGuestText t₀ t₁ u p)
      (budgetTime C 1 1 κ) {level κ QL.BinaryTree.nil})
    (K : ℕ) (q : Programs.Query) (w : ℕ)
    (room : budgetTime C 1 1 (wordsOf (samplerGuestPacket q)).length ≤ 64*w) :
    ∃ μ ∈ programLaws A₀ A₁ q, ∀ f : Programs.Answer q → ℝ≥0∞,
      val (drawn emptyLaw) ((samplerOutside s.prog C K).run true
        (enc (samplerGuestPacket q)).prefixCode w)
        (fun ws _ => f (parseGuestReply q (unpack ws))) (Seen.start _ 0) =
          ∑' a, μ a * f a := by
  let p := samplerGuestPacket q
  let input := wordsOf p
  let T := budgetTime C 1 1 input.length
  let qry : RunQuery := ⟨[input.length],input,T,64*w⟩
  obtain ⟨μ, allowed, textLaw, timely⟩ := samplerGuestText_law run₀ run₁ coins q
  refine ⟨μ, allowed, fun f => ?_⟩
  let write := writeGuestAnswer q
  have typed : (samplerGuestText t₀ t₁ u p).OutLaw ((μ.map write).map some) := by
    simpa only [PMF.map_comp, Function.comp_def] using textLaw
  obtain ⟨ν, law⟩ := exists_isLaw qry s.prog
  have compiled := runs p input.length
  have given := (gives_wordsOf p).begins
  have halts := (compiled.halts input rfl given).2
  have decoded := guestOutputLaw compiled typed rfl given room law
  have pay : ∀ y ∈ ν.support,
      (y.elim 0 fun r => f (parseGuestReply q (bitList r.1))) =
        ((y.bind fun r => (Common.said r.1 : Option BinaryTree)).elim 0 fun v => f (readGuestAnswer q v)) := by
    rintro (_ | ⟨r,j⟩) occurs
    · rfl
    · cases eq : (Common.said r : Option BinaryTree) with
      | none =>
        exfalso
        have supported : none ∈ (ν.map (fun o => o.bind fun r =>
            (Common.said r.1 : Option QL.BinaryTree))).support :=
          (PMF.mem_support_map_iff ..).2 ⟨some (r,j),occurs,eq⟩
        rw [decoded] at supported
        simp at supported
      | some v =>
        change f (parseGuestReply q (bitList r)) = (Common.said r : Option QL.BinaryTree).elim 0 _
        rw [eq]
        exact congrArg f (parseGuestReply_of_said eq)
  change worth emptyLaw ((s.prog.outputWords noOracle [input.length] 0 T w input).map List.ofFn)
    (fun ws _ => f (parseGuestReply q (unpack ws))) [] (Quantum.Ket.zero 0) = _
  rw [worth_map]
  simp_rw [unpack_ofFn_bitsOfWords]
  rw [← worth_map (f := fun r _ => f (parseGuestReply q (bitList r))) (bitsOfWords (64*w)),
    Prog.map_outputWords (words_mul w).le]
  rw [haltingOutputExpectation halts law]
  calc
    _ = ∑' y, ν y * ((y.bind fun r => (Common.said r.1 : Option BinaryTree)).elim 0
        fun v => f (readGuestAnswer q v)) := by
      refine tsum_congr fun y => ?_
      by_cases mem : y ∈ ν.support
      · rw [pay y mem]
      · have zero : ν y = 0 := not_not.mp mem
        simp [zero]
    _ = ∑' a, μ a * f (readGuestAnswer q (write a)) := by
      exact (PMF.tsum_map_mul ν (fun y => y.bind fun r =>
        (Common.said r.1 : Option QL.BinaryTree))
        (fun v => v.elim 0 fun z => f (readGuestAnswer q z))).symm.trans (by
          rw [decoded, PMF.tsum_map_mul, PMF.tsum_map_mul]
          rfl)
    _ = ∑' a, μ a * f a := by
      refine tsum_congr fun a => ?_
      by_cases mem : a ∈ μ.support
      · rw [readGuestAnswer_enc q a (timely a mem)]
      · have zero : μ a = 0 := not_not.mp mem
        simp [zero]

end SubexponentialFiltration
