import SubexponentialFiltration.SamplerGuestCodec
import QL.Close.Long.Basic

namespace SubexponentialFiltration

open QL QL.Alg QL.Tape QL.Sampler Crypto

@[reducible] def SamplerCalls : Interface := .fn (SamplerGuestInput × UnaryNumber) fun _ => BinaryTree

instance : InterfaceCode SamplerCalls :=
  ⟨fun q => enc (show SamplerGuestInput × UnaryNumber from q), fun _ => inferInstanceAs (Enc BinaryTree)⟩

instance : Enc SamplerCalls.Query := InterfaceCode.encQ

instance (q : SamplerCalls.Query) : Enc (SamplerCalls.Answer q) := InterfaceCode.a q

def samplerDial (C : ℕ × ℕ) (q : Programs.Query) : SamplerCalls.Query :=
  let p := samplerGuestPacket q
  (p,⟨budgetTime C 1 1 (bitSize p)⟩)

def samplerCallAnswers : AllowedAnswers SamplerCalls :=
  fun q v => v.size ≤ 256 * leafCount q

def samplerDispatch (C : ℕ × ℕ) (q : Programs.Query) : Alg SamplerCalls (Programs.Answer q) :=
  (Alg.ask (S := SamplerCalls) (samplerDial C q)).bind fun v => .pure (readGuestAnswer q v)

theorem samplerDispatch_sure (C : ℕ × ℕ) (q : Programs.Query) :
    (samplerDispatch C q).Sure samplerCallAnswers (timedProgramAnswers q) :=
  .bind (.ask fun _ a => a) fun v _ => .pure (readGuestAnswer_timed q v)

theorem samplerDispatch_asks (C : ℕ × ℕ) (q : Programs.Query) (s : SamplerCalls.Query)
    (asked : (samplerDispatch C q).Asked samplerCallAnswers s) : s = samplerDial C q := by
  exact (Asks.bind (.ask rfl) (fun _ _ => Asks.pure) : (samplerDispatch C q).Asks _ (· = samplerDial C q)) s asked

theorem poly_samplerDial {Γ : Ctx} {q : Γ.ι → Programs.Query} (C : ℕ × ℕ)
    (p : Poly Γ fun i => samplerGuestPacket (q i)) : Poly Γ fun i => samplerDial C (q i) := by
  have pair : Poly Γ (fun i : Γ.ι => (samplerDial C (q i) : SamplerGuestInput × UnaryNumber)) :=
    p.mk ((Poly.un_const (budget 1 1 ^ C.1)).un_mul
      (((Poly.un_const 64).un_mul p.un_bitSize).un_pow C.2))
  exact pair.of_enc fun _ => rfl

private theorem feas_samplerDispatch_of {Γ : Ctx} {q : Γ.ι → Programs.Query} (C : ℕ × ℕ)
    (p : Poly Γ fun i => samplerGuestPacket (q i))
    (read : Poly (Γ.ext (fun _ => BinaryTree) fun i v => samplerCallAnswers (samplerDial C (q i)) v)
      fun i => readGuestAnswer (q i.1) i.2.1) :
    Brisk Γ (fun _ => samplerCallAnswers) fun i => samplerDispatch C (q i) := by
  have dial := poly_samplerDial C p
  have small : Small Γ (fun _ => BinaryTree) (fun i => samplerCallAnswers (samplerDial C (q i))) :=
    .of_le ((PBd.const 256).mul dial.leafCount) fun _ _ h => h
  have call : Brisk Γ (fun _ => samplerCallAnswers) fun i => Alg.ask (samplerDial C (q i)) :=
    .ask dial small
  exact .bind call (.pure read)

set_option maxHeartbeats 2000000 in
theorem feas_samplerDispatch {Γ : Ctx} {P : Γ.ι → Programs.Query → Prop} (C : ℕ × ℕ) :
    Brisk (Γ.query (fun _ => Programs) P) (fun _ => samplerCallAnswers)
      fun i => samplerDispatch C i.2.1 := by
  refine .query_add (S := fun _ => clockSig ⊞ clockSig) (S' := fun _ => coinSig)
    (h := fun _ => samplerDispatch C) (ans := fun _ => samplerCallAnswers) ?_ ?_
  · refine .query_add (S := fun _ => clockSig) (S' := fun _ => clockSig)
      (h := fun _ q => samplerDispatch C (.inl q)) (ans := fun _ => samplerCallAnswers) ?_ ?_
    · let Δ := Γ.query (fun _ => clockSig) fun i q => P i (.inl (.inl q))
      have query : Poly Δ (fun p => p.2.1) := .query
      exact feas_samplerDispatch_of C (poly_guestClockPacket query 0)
        (poly_readGuestClock query.weaken Poly.var)
    · let Δ := Γ.query (fun _ => clockSig) fun i q => P i (.inl (.inr q))
      have query : Poly Δ (fun p => p.2.1) := .query
      exact feas_samplerDispatch_of C (poly_guestClockPacket query 1)
        (poly_readGuestClock query.weaken Poly.var)
  · let Δ := Γ.query (fun _ => coinSig) fun i n => P i (.inr n)
    have count : PolyU Δ (fun p => p.2.1) := .query
    have packet : Poly Δ (fun i => samplerGuestPacket (.inr i.2.1)) :=
      (show Poly Δ (fun _ => (2 : ℕ)) from .const 2).mk
        ((show Poly Δ (fun _ => ([] : List UnaryNumber)) from .nil).mk
          ((show Poly Δ (fun _ => ([] : List Word)) from .nil).mk
          (count.mk (Poly.un_const 0))))
    exact feas_samplerDispatch_of C packet (poly_readGuestCoins count.weaken Poly.var)

abbrev samplerRawAnswers : AllowedAnswers (rawSig SamplerCalls.Query) := rawAns ⊤

def samplerServer (q : SamplerCalls.Query) : Alg (rawSig SamplerCalls.Query) BinaryTree :=
  shortCall q (progCall true q) (fun a => BinaryTree.parse a.tail)

theorem serves_samplerServer {Γ : Ctx} {ok : Γ.ι → SamplerCalls.Query → Prop} :
    Server Γ ok (fun _ => samplerRawAnswers) (fun _ q => samplerServer q) := by
  let Δ := Γ.query (fun _ => SamplerCalls) ok
  have posed : Poly Δ (fun p : Δ.ι => (p.2.1 : SamplerGuestInput × UnaryNumber)) :=
    (show Poly Δ (fun p : Δ.ι => p.2.1) from .query).of_enc fun _ => rfl
  have len : PolyU Δ (fun p => (progCall true p.2.1).2.1) := by
    refine ((Poly.un_const 2).un_mul posed.snd |>.un_add (.un_const 1)).congr fun p => ?_
    have h := BinaryTree.length_prefixCode (BinaryTree.ofUnary p.2.1.2.n)
    simp only [BinaryTree.size_ofUnary] at h
    apply congrArg UnaryNumber.mk
    exact (show (BinaryTree.ofUnary p.2.1.2.n).prefixCode.length = 2 * p.2.1.2.n + 1 by omega).symm
  have short : InFrame Δ (fun _ => []) (fun _ => 0) (fun _ => tab [])
      (fun _ => samplerRawAnswers) (fun _ _ => tab []) fun p => samplerServer p.2.1 := by
    exact inFrame_short (Γ := Δ) (g := fun p => p.2.1) .nil (.const true) len
      posed.fst.bitsOf (fun _ _ h => h.1.le) Poly.var.list_tail.val_parse
  have empty : Tape.tab [] = Tape.tab [[], []] := by
    ext j
    obtain (_ | _ | j) := j <;> rfl
  exact (short.starts fun _ => empty).ends fun _ _ _ => empty

end SubexponentialFiltration
