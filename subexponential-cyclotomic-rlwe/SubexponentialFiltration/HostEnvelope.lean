import SubexponentialFiltration.PackedTrusted
import SubexponentialFiltration.BlockEventBound

namespace SubexponentialFiltration

open QL QL.P01 PrimeFiltration

/-- Bounds the total tower and classical block allowances on any
instance with the given Hermitian ambient degree. -/
def hostEnvelope (c N : ℕ) : ℕ :=
  2^scheduledEnvelopeIndex c N

theorem hostEnvelope_poly {Γ : Ctx} {N : Γ.ι → ℕ} (c : ℕ) (n : PolyU Γ N) :
    Poly Γ (fun i => hostEnvelope c (N i)) := by
  let k := chooseBlock_polyU n
  let two : Poly Γ (fun _ => (2 : ℕ)) := .const 2
  let L := two.un_clog (two.nat_mul n.toPoly)
  let K := two.un_clog k.un_succ.toPoly
  let Q := (((Poly.un_const 2).un_mul n).un_div k.toPoly).un_succ.un_mul K
  let depth := (((Poly.un_const 20).un_mul L).un_add (.un_const 40)).un_add ((Poly.un_const 2).un_mul Q)
  exact two.nat_pow ((((Poly.un_const c).un_mul
    (((Poly.un_const 2).un_mul depth).un_add ((Poly.un_const 3).un_mul L))).un_add k).un_add (.un_const 3))

theorem hostEnvelope_ge {c N n m : ℕ}
    (events : ∀ {N n m k : ℕ}, 2 ≤ N → n ≤ N → m ≤ 2*N^2 →
      scheduledPlaneEvents N n m k ≤ 2^(c*(2*seedExponent n m k+3*Nat.clog 2 (2*N))))
    (hN : 2 ≤ N) (hn : n ≤ N) (hm : m ≤ 2*N^2) :
    2^(chooseBlock N+1) + 2*(scheduledPlaneEvents N n m (chooseBlock N)+1) ≤ hostEnvelope c N := by
  let k := chooseBlock N
  let l := Nat.clog 2 (2*N)
  let Q := (2*N/k+1)*Nat.clog 2 (k+1)
  let e := c*(2*(20*l+40+2*Q)+3*l)
  have seed : seedExponent n m k ≤ 20*l+40+2*Q := by
    refine (seedExponent_le (k := k) hN hn hm).trans ?_
    unfold Q
    gcongr
  have recBound : scheduledPlaneEvents N n m k ≤ 2^e := by
    refine (events hN hn hm).trans ?_
    unfold e
    gcongr
  have block : 2^(k+1) ≤ 2^(e+k)*2 := by
    rw [← pow_succ]
    exact Nat.pow_le_pow_right two_pos (by omega)
  have each : 2^e ≤ 2^(e+k) := Nat.pow_le_pow_right two_pos (Nat.le_add_right ..)
  have one : 1 ≤ 2^(e+k) := Nat.one_le_pow _ _ two_pos
  change 2^(k+1) + 2*(scheduledPlaneEvents N n m k+1) ≤ 2^(e+k+3)
  rw [show (2 : ℕ)^(e+k+3) = 8*2^(e+k) by rw [pow_add]; omega]
  omega

theorem hostEnvelope_exp (c : ℕ) {N : ℕ} (hN : 2 ≤ N) :
    (hostEnvelope c N : ℝ) ≤ Real.exp ((c+1)*2000*Real.sqrt ((N:ℝ)*Real.log (2*N))) := by
  unfold hostEnvelope
  calc
    _ = Real.exp ((scheduledEnvelopeIndex c N : ℝ) * Real.log 2) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num), Nat.cast_pow, Nat.cast_ofNat]
    _ ≤ _ := Real.exp_le_exp.mpr (scheduledEnvelopeIndex_le c hN)

end SubexponentialFiltration
