/-
The assembly call proof is adapted from QL/Host/Stacks/Guest.lean.
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0. SPDX-License-Identifier: Apache-2.0
-/
import QL.Host.Stacks.Guest
import QL.Machine.Runs.Halting
import QL.Machine.Runs.Partial
import Crypto.Machine.Space
import Crypto.Machine.Footprint
import QL.Machine.Value.Worst
import QL.Host.Stacks.Valued

namespace SubexponentialFiltration

open QL QL.Tape Crypto Crypto.Asm Crypto.Asm.Code Crypto.Comp ITree
open scoped ENNReal
open Prog (Store wt)

/-- A closed quantum guest returning words from its classical output tape.
The classical host lends it an empty qubit bank. -/
def QuantumReturns (A : Prog Empty Empty) (q : List Word) (n : ℕ)
    (t : Comp noOracle (List Word)) (T S : ℕ) : Prop :=
  A.Runs noOracle 0 0 (Store.start [q.length] q).forget t fun a D κ =>
    a = readWords D.mem (D.aregs 0) n ∧ κ.steps ≤ T ∧ κ.space ≤ S

theorem answersClosedQuantum {Ω Ξ : Type} {Θ : QSig Ω Ξ} {Z : Zone}
    {q : List Word} {n T S : ℕ} {A : Prog Empty Empty} {t : Comp noOracle (List Word)}
    (ret : QuantumReturns A q n t T S) (space : S + 20 * wt Z.far ≤ Z.hosted) :
    Z.Answers (closedC A) q n (nameless Θ t) (20 * (T + q.length + n + 1)) := by
  intro C ⟨h₆,h₇,zero,mem,lo,hi,far⟩ bnd
  have address := And.intro (Prog.awt_le_self (q.length + n)) (Prog.awt_mono (hi.le.trans far))
  rw [← fresh_zero (nameless Θ t)]
  have entry : onArea.Reads (.reg 11) C 0 q.length n 0 q.length := ⟨zero,h₆,h₇,rfl,h₆⟩
  have guest : A.Runs noOracle 0 0 (C.guest 0 q.length q.length) t fun a D κ =>
      a = readWords D.mem (D.aregs 0) n ∧ κ.steps ≤ T ∧ κ.space ≤ S := by
    rw [Store.guest,mem]
    exact ret
  refine (runs_closed_le (M := Z.foot) (T := q.length + n) entry guest (by omega)
    (fun i _ => ⟨by omega,by omega⟩) fun _ _ _ ⟨_,_,_⟩ =>
      Nat.cast_le.2 (by rw [Prog.wt_eq] at space; omega)).mono ?_
  rintro ws _ _ ⟨G,κ,⟨rfl,steps,-⟩,rfl,cost⟩
  rw [Nat.zero_add]
  exact ⟨bnd,⟨by simp,readWords_writeAt ..,rfl,fun _ _ => rfl,
    fun a ha => writeAt_outside _ _ _ (.inl ha)⟩,by omega⟩

theorem lendsClosedQuantum {A : Prog Empty Empty} {X : Outside noOracle} {S : ℕ}
    (h : ∀ b q n, X.ok b q n → b = true ∧
      QuantumReturns A (pack q) n (X.run b q n) (X.time b q n) (S + (pack q).length)) :
    Lends (extDet A) X S := by
  refine ⟨fun | false => .skip | true => tame_closedC, fun Z b q n ok _ space => ?_⟩
  obtain ⟨rfl,ret⟩ := h b q n ok
  have ans : Z.Answers (closedC A) (pack q) n (nameless noOracle (X.run true q n))
      (20 * (X.time true q n + (pack q).length + n + 1)) := by
    intro C asked
    exact answersClosedQuantum ret (by have := asked.hi; omega) C asked
  exact nameless_self (X.run true q n) ▸ (ans.le (by omega)).finishes tame_closedC

/-- The actual output tree of a halting guest gives a closed-call certificate. -/
theorem quantumReturns_of_halts {A : Prog Empty Empty} {q : List Word} {T : ℕ}
    (h : HaltsOn A [q.length] q T) (n : ℕ) :
    QuantumReturns A q n ((A.outputWords noOracle [q.length] 0 T n q).map List.ofFn)
      T (T+q.length) := by
  have space : (A.tree noOracle 0 0 (.start [q.length] q) T).All fun _ r => r.2.space ≤ T := by
    refine h.steps_le.of_path fun _ r path => ?_
    have steps := (haltsOn_iff.1 h).path path
    have start := Store.fp_start_le (ps := [q.length]) (T := q.length) (by simp) q
    have grown := Prog.space_le_of_path_tree path
    simp at steps start
    omega
  have run : A.Runs noOracle 0 0 (Store.start [q.length] q).forget
      (A.tree noOracle 0 0 (.start [q.length] q) T) fun r D κ =>
        D = r.1.forget ∧ κ.steps ≤ T ∧ κ.space ≤ T+q.length := by
    refine (Prog.runs_guest h.steps_le.total).of_path ?_
    rintro _ _ _ κ path ⟨rfl,steps,hS⟩
    exact ⟨κ,le_rfl,rfl,steps ▸ (Nat.le_add_left _ _).trans (h.steps_le.path path),
      hS.trans (Nat.add_le_add_right (space.path path) _)⟩
  unfold Prog.outputWords
  rw [ITree.map_map]
  refine .map (run.mono ?_)
  rintro r D κ ⟨rfl,hT,hS⟩
  exact ⟨r.1.ofFn_words n,hT,hS⟩

/-- A finite valuation under the physical qubit counter certifies the actual
width of the host machine, including all branch prefixes. -/
theorem pricedQubits {P : Prog Empty Empty} {ps : List ℕ} {input : List Word} {S : ℕ∞}
    {q : ℕ} {B : ℝ≥0∞}
    (h : Priced P ps input S (tall noOracle q) 0 (fun _ _ => 0) 0 B) (finite : B < ⊤) :
    QubitsOn P ps input q := by
  refine qubitsOn_iff.2 fun n => ?_
  have cut := qubitsWithin_of_val_tall zero_le ((h n).trans_lt finite)
  rw [Prog.tree, QL.Tape.tree_eq_ptree]
  exact cut.bind_leaf fun ⟨o, _⟩ _ le => by cases o; exacts [⟨le, nofun⟩, le]

/-- A bound in the worst-case valuation controls physical halting, without a
classicality premise on the program. -/
theorem pricedHalts {P : Prog Empty Empty} {ps : List ℕ} {input : List Word} {S : ℕ∞}
    {T : ℕ} {F : List Bool → Unit → ℝ≥0∞}
    (h : Priced P ps input S (worst noOracle) 1 F () T) :
    HaltsOn P ps input (P.length + (ps.map Prog.wt).sum + T + 1) := by
  have long : T < P.length + (ps.map Prog.wt).sum + T + 1 := by omega
  refine haltsOn_iff.2 ((h.all_tree (ar := Arity.empty) (p := 0) nofun long).mono ?_)
  intro es r bound
  have steps : r.2.steps ≤ T := (Nat.le_add_right ..).trans (by simpa using bound.1)
  exact Nat.le_succ_of_le (Nat.add_le_add_left steps _)

end SubexponentialFiltration
