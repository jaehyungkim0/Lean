import SubexponentialFiltration.ScheduledPlane

namespace SubexponentialFiltration

open QL QL.P01 PrimeFiltration OneField

theorem seedRoundAllowance_poly {Γ : Ctx} {n m : Γ.ι → ℕ}
    (hn : Poly Γ n) (hm : Poly Γ m) :
    Poly Γ fun i => seedRoundAllowance (n i) (m i) :=
  let B := (((QL.Poly.const 320).nat_mul (hn.nat_mul hm)).nat_mul hn).nat_pow (Poly.un_const 2)
  let logs := ((QL.Poly.const 20).nat_mul hn).nat_log2.nat_add (QL.Poly.const 1)
  ((QL.Poly.const 2).nat_mul B).nat_mul logs

theorem blockAmplitude_poly {Γ : Ctx} {d k : Γ.ι → ℕ} (hd : PolyU Γ d) (hk : Poly Γ k) :
    Poly Γ fun i => blockAmplitude (d i) (k i) :=
  let kp := hk.nat_add (QL.Poly.const 1)
  let exp := ((hd.un_sub (Poly.un_const 1)).un_div hk).un_succ
  Poly.ite' (((QL.Poly.const 1).nat_le hk).and' (kp.nat_lt hd.toPoly))
    ((QL.Poly.const 2).nat_mul (kp.nat_pow exp)) hd.toPoly

theorem seedExponent_polyU {Γ : Ctx} {n m k : Γ.ι → ℕ}
    (hn : PolyU Γ n) (hm : Poly Γ m) (hk : Poly Γ k) :
    PolyU Γ fun i => seedExponent (n i) (m i) (k i) :=
  let allowance := seedRoundAllowance_poly hn.toPoly hm
  let amp := (blockAmplitude_poly ((Poly.un_const 2).un_mul hn) hk).nat_pow (Poly.un_const 2)
  let risk := ((QL.Poly.const 2).nat_mul hm).nat_mul amp
  (QL.Poly.const 2).un_clog ((QL.Poly.const 4).nat_max (((QL.Poly.const 8).nat_mul allowance).nat_mul risk))

theorem weakQuality_poly {Γ : Ctx} {N n m k j : Γ.ι → ℕ}
    (hN : Poly Γ N) (hn : PolyU Γ n) (hm : Poly Γ m) (hk : Poly Γ k) (hj : PolyU Γ j) :
    Poly Γ fun i => weakQualityAt (N i) (n i) (m i) (k i) (j i) :=
  let lg := (QL.Poly.const 2).un_clog ((QL.Poly.const 2).nat_mul hN)
  (QL.Poly.const 2).nat_pow ((seedExponent_polyU hn hm hk).un_sub (hj.un_mul (lg.un_sub (Poly.un_const 1))))

theorem weakQualityDepth_polyU {Γ : Ctx} {N n m k : Γ.ι → ℕ} (d : ℕ)
    (hN : Poly Γ N) (hn : PolyU Γ n) (hm : Poly Γ m) (hk : Poly Γ k) :
    PolyU Γ fun i => weakQualityDepth (N i) (n i) (m i) (k i) d := by
  let lg := (QL.Poly.const 2).un_clog ((QL.Poly.const 2).nat_mul hN)
  let low := lg.un_mul (Poly.un_const (4*d))
  let e := seedExponent_polyU hn hm hk
  let branch := ((e.un_sub low).un_div (lg.un_sub (Poly.un_const 1)).toPoly).un_succ
  apply PolyU.of_le (Poly.ite' (e.toPoly.nat_lt low.toPoly) (QL.Poly.const 0) branch.toPoly) branch
  intro i
  split <;> first | exact Nat.zero_le _ | exact le_rfl

theorem gainDyadicBase_polyU {Γ : Ctx} {N : Γ.ι → ℕ} (hN : PolyU Γ N) :
    PolyU Γ fun i => gainDyadicBase (N i) := by
  let x := (Poly.un_const 2).un_mul hN
  have h := (QL.Poly.const 2).nat_pow ((QL.Poly.const 2).un_clog x.toPoly)
  apply PolyU.of_le h ((Poly.un_const 2).un_mul x.un_succ)
  intro i
  have le : 2 * N i ≤ 2 * N i + 1 := Nat.le_succ _
  exact (Nat.pow_le_pow_right (by decide) (Nat.clog_mono_right 2 le)).trans
    (Nat.pow_clog_lt_mul (by decide) (by omega : 0 < 2*N i+1)).le

theorem gainLastIndex_polyU {Γ : Ctx} {N : Γ.ι → ℕ} (d : ℕ) (hN : PolyU Γ N) :
    PolyU Γ fun i => gainLastIndex (N i) d :=
  ((gainDyadicBase_polyU hN).un_pow (4*d)).un_div (QL.Poly.const 2)

end SubexponentialFiltration
