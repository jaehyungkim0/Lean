import SubexponentialFiltration.SamplerRepays
import SubexponentialFiltration.StatePayoff

namespace SubexponentialFiltration

open QL QL.Alg QL.Common QL.Sampler QL.Tape QL.Machine Crypto Crypto.Comp ITree
open scoped ENNReal

theorem samplerOutside_scoped (A : Prog Empty Empty) (C : ℕ × ℕ) (K : ℕ)
    (b : Bool) (q : List Bool) (w : ℕ) :
    ((samplerOutside A C K).run b q w).Scoped 0 := by
  unfold samplerOutside
  exact scopedFrom_map.2 (scopedFrom_map.2 (Prog.scoped_tree _))

private theorem worthZeroKet {α : Type} (t : Comp noOracle α) (f : α → ℝ≥0∞)
    (ψ : Quantum.Ket 0) :
    worth emptyLaw t (fun a _ => f a) [] ψ =
      worth emptyLaw t (fun a _ => f a) [] (Quantum.Ket.zero 0) := by
  rw [← worth_live]
  let ψ' := live ψ
  have eq : ψ' = (ψ' 0) • Quantum.Ket.zero 0 := by
    funext i
    have same : i = 0 := Subsingleton.elim _ _
    rw [same]
    simp [Quantum.Ket.zero]
  have nonzero : ψ' 0 ≠ 0 := by
    intro zero
    exact nsq_live ψ (by rw [show live ψ = ψ' from rfl, eq, zero, zero_smul, Quantum.nsq_zero])
  exact (congrArg (worth emptyLaw t (fun a _ => f a) []) eq).trans (worth_smul nonzero)

theorem samplerDial_room (C : ℕ × ℕ) (q : Programs.Query) :
    budgetTime C 1 1 (wordsOf (samplerGuestPacket q)).length ≤
      64 * (samplerRaw (samplerDial C q)).2.1 := by
  have bound : budgetTime C 1 1 (wordsOf (samplerGuestPacket q)).length ≤
      budgetTime C 1 1 (bitSize (samplerGuestPacket q)) := by
    unfold budgetTime
    gcongr
    exact length_wordsOf_le_bitSize _
  refine bound.trans ?_
  have len := BinaryTree.length_prefixCode (BinaryTree.ofUnary (samplerDial C q).2.n)
  rw [BinaryTree.size_ofUnary] at len
  change (samplerDial C q).2.n ≤ 64 * (BinaryTree.ofUnary (samplerDial C q).2.n).prefixCode.length
  omega

set_option maxHeartbeats 1800000 in
theorem samplerDispatch_drawn {A₀ A₁ : Prog Empty Empty} {t₀ t₁ u}
    (run₀ : Runner A₀ t₀) (run₁ : Runner A₁ t₁) (coins : QL.Coins u)
    {s : Long.Source} {C : ℕ × ℕ} {level : ℕ → BinaryTree → ℕ}
    (runs : ∀ p κ, Long.Runs s κ (enc p) (samplerGuestText t₀ t₁ u p)
      (budgetTime C 1 1 κ) {level κ QL.BinaryTree.nil})
    (K : ℕ) (q : Programs.Query)
    {v : Programs.Answer q → Seen Arity.empty → ℝ≥0∞} {f : Programs.Answer q → ℝ≥0∞}
    (le : ∀ a, timedProgramAnswers q a → ∀ μ : Seen Arity.empty, μ.2.1 = 0 → v a μ ≤ f a)
    (μ : Seen Arity.empty) (dim : μ.2.1 = 0) :
    (samplerDispatch C q).wp (samplerValue s.prog C K (drawn emptyLaw) 0) 0 v μ ≤
      (programLaws A₀ A₁).fn 0 q f := by
  let dial := samplerDial C q
  let w := (samplerRaw dial).2.1
  let p := samplerGuestPacket q
  let X := samplerOutside s.prog C K
  let process := X.run true (enc p).prefixCode w
  have bound : (samplerDispatch C q).wp (samplerValue s.prog C K (drawn emptyLaw) 0) 0 v μ ≤
      val (drawn emptyLaw) process (fun ws _ => f (parseGuestReply q (unpack ws))) μ := by
    unfold samplerDispatch
    rw [wp_bind,wp_ask]
    change 0 * _ + val (drawn emptyLaw) process
      (fun ws ν => ⨅ _ : ws.length = w, v (parseGuestReply q (unpack ws)) ν) μ ≤ _
    rw [zero_mul,zero_add]
    refine ((averages_drawn (K := emptyLaw)).level.val_le
      (dim.symm ▸ samplerOutside_scoped s.prog C K true (enc p).prefixCode w)
      (c := 0) ?_).trans_eq (zero_add _)
    intro es ws path ν good
    have len := samplerOutside_length s.prog C K true (enc p).prefixCode w path
    exact (iInf_le _ len).trans ((le _ (readGuestAnswer_timed q _) ν (good.trans dim)).trans_eq (zero_add _).symm)
  obtain ⟨ν, allowed, law⟩ :=
    samplerOutside_expectation run₀ run₁ coins runs K q w (samplerDial_room C q)
  refine bound.trans (_root_.le_trans ?_ ((zero_add _).ge.trans (Laws.le_fn (p := 0) (f := f) allowed)))
  obtain ⟨log,⟨d,ψ⟩⟩ := μ
  change d = 0 at dim
  subst d
  have empty : log = [] := transcript_empty log
  subst log
  exact (worthZeroKet process (fun ws => f (parseGuestReply q (unpack ws))) ψ).le.trans (law f).le

theorem samplerDispatch_worst {A : Prog Empty Empty} {C : ℕ × ℕ} {K z : ℕ} (q : Programs.Query)
    (width : (wordsOf (samplerDial C q).1).length ≤ K)
    {v : Programs.Answer q → Unit → ℝ≥0∞} {f : Programs.Answer q → ℝ≥0∞}
    (le : ∀ a, timedProgramAnswers q a → v a () ≤ f a) :
    (samplerDispatch C q).wp ((samplerValue A C K (worst noOracle) 30).price z) z v () ≤
      (Laws.on timedProgramAnswers).fn (fun _ => (z+30*budgetTime C 1 1 K : ℕ)) q f := by
  let dial := samplerDial C q
  let w := (samplerRaw dial).2.1
  let p := samplerGuestPacket q
  let X := samplerOutside A C K
  let process := X.run true (enc p).prefixCode w
  let L := budgetTime C 1 1 K
  have ok := samplerRaw_ok (A := A) (C := C) width
  have time := samplerOutside_time _ _ _ ok
  unfold samplerDispatch
  rw [wp_bind,wp_ask]
  change z + (30 * (X.time true (enc p).prefixCode w : ℕ) +
    val (worst noOracle) process (fun ws ν => ⨅ _ : ws.length = w, v (parseGuestReply q (unpack ws)) ν) ()) ≤ _
  rw [← add_assoc, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Laws.fn_eq (L := Laws.on timedProgramAnswers)]
  have timeBound : X.time true (enc p).prefixCode w ≤ budgetTime C 1 1 K := time
  refine add_le_add (add_le_add le_rfl (show (30 : ℝ≥0∞) * (X.time true (enc p).prefixCode w : ℕ) ≤ 30 * (budgetTime C 1 1 K : ℕ) from mul_le_mul_right (Nat.cast_le.2 timeBound) _)) ?_
  refine val_worst_le fun es ws path => ?_
  have len := samplerOutside_length A C K true (enc p).prefixCode w path
  refine (iInf_le _ len).trans ((le _ (readGuestAnswer_timed q _)).trans ?_)
  simpa only [Pi.zero_apply,zero_add] using Laws.le_fn_on (p := 0) (f := f) (readGuestAnswer_timed q (BinaryTree.parse (unpack ws).tail))

theorem samplerDispatch_tall {s : Long.Source} {C : ℕ × ℕ} {level : ℕ → BinaryTree → ℕ}
    {guest : SamplerGuestInput → Alg runSig (Option BinaryTree)}
    (runs : ∀ p κ, Long.Runs s κ (enc p) (guest p) (budgetTime C 1 1 κ) {level κ QL.BinaryTree.nil})
    {K : ℕ} (q : Programs.Query)
    (width : (wordsOf (samplerDial C q).1).length ≤ K)
    {v : Programs.Answer q → ℕ → ℝ≥0∞} {f : Programs.Answer q → ℝ≥0∞}
    (le : ∀ a, timedProgramAnswers q a → v a 0 ≤ f a) :
    (samplerDispatch C q).wp (samplerValue s.prog C K (tall noOracle (budgetTime C 1 1 K)) 0) 0 v 0 ≤
      (Laws.on timedProgramAnswers).fn 0 q f := by
  let dial := samplerDial C q
  let w := (samplerRaw dial).2.1
  let p := samplerGuestPacket q
  let X := samplerOutside s.prog C K
  let process := X.run true (enc p).prefixCode w
  let L := budgetTime C 1 1 K
  have ok := samplerRaw_ok (A := s.prog) (C := C) width
  have safe : QubitsWithin (L : ℕ) 0 process := samplerOutside_qubits runs ok
  have total : process.Total := by
    exact all_map.2 (all_map.2 (haltsOn_iff.1 (samplerOutside_halts runs ok).1).total)
  unfold samplerDispatch
  rw [wp_bind,wp_ask]
  change 0 * _ + val (tall noOracle L) process
    (fun ws ν => ⨅ _ : ws.length = w, v (parseGuestReply q (unpack ws)) ν) 0 ≤ _
  rw [zero_mul,zero_add]
  refine ((level_tall (N := (L : ℕ))).val_le (c := (Laws.on timedProgramAnswers).fn 0 q f)
    (samplerOutside_scoped s.prog C K true (enc p).prefixCode w) (g := fun _ _ => 0) ?_).trans_eq ?_
  · intro es ws path ν good
    have len := samplerOutside_length s.prog C K true (enc p).prefixCode w path
    have bound : f (parseGuestReply q (unpack ws)) ≤ (Laws.on timedProgramAnswers).fn 0 q f := by
      simpa only [Pi.zero_apply,zero_add] using Laws.le_fn_on (p := 0) (f := f)
        (show timedProgramAnswers q (parseGuestReply q (unpack ws)) from readGuestAnswer_timed q _)
    exact (iInf_le _ len).trans ((good.symm ▸ le _ (readGuestAnswer_timed q _)).trans
      (bound.trans_eq (add_zero _).symm))
  · rw [val_tall_eq_zero total safe, add_zero]

end SubexponentialFiltration
