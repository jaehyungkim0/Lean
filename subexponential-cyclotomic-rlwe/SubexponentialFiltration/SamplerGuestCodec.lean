import SubexponentialFiltration.SamplerGuestText
import QL.Close.Long.Basic

namespace SubexponentialFiltration

open QL QL.Alg QL.Sampler Crypto

def guestClockPacket (tag : ℕ) (q : RunQuery) : SamplerGuestInput :=
  (tag,q.ps.map UnaryNumber.mk,q.input,⟨q.T⟩,⟨q.m⟩)

theorem guestClockPacket_query (tag : ℕ) (q : RunQuery) :
    samplerGuestQuery (guestClockPacket tag q) = q := by
  cases q
  simp [samplerGuestQuery,guestClockPacket,List.map_map,Function.comp_def]

def samplerGuestPacket : Programs.Query → SamplerGuestInput
  | .inl (.inl q) => guestClockPacket 0 q
  | .inl (.inr q) => guestClockPacket 1 q
  | .inr n => (2,[],[],⟨n⟩,⟨0⟩)

def readGuestClock (q : RunQuery) (v : QL.BinaryTree) : clockSig.Answer q :=
  (dec v : Option (ℕ × ℕ)).bind fun y =>
    if y.2 ≤ q.T then some (BitVec.ofNat q.m y.1,y.2) else none

def readGuestAnswer : ∀ q : Programs.Query, QL.BinaryTree → Programs.Answer q
  | .inl (.inl q) => readGuestClock q
  | .inl (.inr q) => readGuestClock q
  | .inr _ => fun v i => (dec v : List Bool).getD i.1 false

theorem readGuestClock_timed (q : RunQuery) (v : QL.BinaryTree) :
    ∀ z ∈ readGuestClock q v, z.2 ≤ q.T := by
  intro z mem
  unfold readGuestClock at mem
  obtain ⟨a,_,trace⟩ := Option.bind_eq_some_iff.mp (Option.mem_def.mp mem)
  split at trace
  · have eq : (BitVec.ofNat q.m a.1,a.2) = z := Option.some.inj trace
    rw [← eq]
    exact ‹a.2 ≤ q.T›
  · cases trace

theorem readGuestAnswer_timed (q : Programs.Query) (v : QL.BinaryTree) :
    timedProgramAnswers q (readGuestAnswer q v) := by
  rcases q with ((q|q)|n)
  · exact readGuestClock_timed q v
  · exact readGuestClock_timed q v
  · trivial

theorem readGuestClock_enc (q : RunQuery) (a : clockSig.Answer q)
    (timely : ∀ z ∈ a, z.2 ≤ q.T) : readGuestClock q (encodeGuestClock a) = a := by
  unfold readGuestClock encodeGuestClock
  rw [dec_enc]
  cases a with
  | none => rfl
  | some a => simp [ite_eq_left (timely a rfl)]

def writeGuestAnswer : ∀ q : Programs.Query, Programs.Answer q → QL.BinaryTree
  | .inl (.inl _) => encodeGuestClock
  | .inl (.inr _) => encodeGuestClock
  | .inr _ => encodeGuestCoins

theorem readGuestAnswer_enc (q : Programs.Query) (a : Programs.Answer q)
    (timely : timedProgramAnswers q a) : readGuestAnswer q (writeGuestAnswer q a) = a := by
  rcases q with ((q|q)|n)
  · exact readGuestClock_enc q a timely
  · exact readGuestClock_enc q a timely
  · funext i
    change (dec (enc (List.ofFn a)) : List Bool).getD i.1 false = a i
    rw [dec_enc, List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]

theorem poly_guestClockPacket {Γ : Ctx} {q : Γ.ι → RunQuery} (input : Poly Γ q) (tag : ℕ) :
    Poly Γ (fun i => guestClockPacket tag (q i)) := by
  have parts : Poly Γ (fun i => ((q i).ps.map UnaryNumber.mk,(q i).input,
    UnaryNumber.mk (q i).T,UnaryNumber.mk (q i).m)) := input
  exact (QL.Poly.const tag).mk parts

set_option maxHeartbeats 2600000 in
theorem poly_readGuestClock {Γ : Ctx} {q : Γ.ι → RunQuery} {v : Γ.ι → QL.BinaryTree}
    (input : Poly Γ q) (tree : Poly Γ v) : Poly Γ (fun i => readGuestClock (q i) (v i)) := by
  have parts : Poly Γ (fun i => ((q i).ps.map UnaryNumber.mk,(q i).input,
    UnaryNumber.mk (q i).T,UnaryNumber.mk (q i).m)) := input
  have ready := (PolyDec.nat.prod .nat).option.app tree
  have time : PolyU Γ (fun i => (q i).T) := parts.snd.snd.fst
  have width : PolyU Γ (fun i => (q i).m) := parts.snd.snd.snd
  change Poly Γ (fun i => (dec (v i) : Option (ℕ × ℕ)).bind fun y =>
    if y.2 ≤ (q i).T then some (BitVec.ofNat (q i).m y.1,y.2) else none)
  refine Poly.option_bind ready ?_
  exact .ite' (Poly.var.snd.nat_le time.toPoly.weaken)
    (.some ((Poly.bv_ofNat width.weaken Poly.var.fst).mk Poly.var.snd)) .none

theorem poly_readGuestCoins {Γ : Ctx} {n : Γ.ι → ℕ} {v : Γ.ι → QL.BinaryTree}
    (hn : PolyU Γ n) (tree : Poly Γ v) :
    Poly Γ (fun i => readGuestAnswer (.inr (n i)) (v i)) :=
  .lam (.fin hn) (((PolyDec.bool.list.app tree).weaken.list_getD Poly.var.fin_val (.const false)))

end SubexponentialFiltration
