import SubexponentialFiltration.ResourceGrowth

namespace SubexponentialFiltration

open QL QL.P01 QL.Common QL.Sampler PrimeFiltration

/-- Fixed coefficients of the proofs of the written-size and event
bounds. They are constants of the compiled program for the chosen rank cap. -/
structure ClockCoefficients where
  tower : ℕ
  dimension : ℕ × ℕ
  request : ℕ × ℕ
  events : ℕ × ℕ
  output : ℕ × ℕ
  trusted : ℕ

def clockPolynomial (a : ℕ × ℕ) (size : ℕ) : ℕ :=
  2^a.1 * (size+1)^a.2

theorem poly_clockPolynomial {Γ : Ctx} {size : Γ.ι → ℕ} (a : ℕ × ℕ) (h : Poly Γ size) :
    Poly Γ (fun i => clockPolynomial a (size i)) :=
  (QL.Poly.const (2^a.1 : ℕ)).nat_mul (h.nat_succ.nat_pow (.un_const a.2))

structure InstanceClocks where
  request : ℕ
  localClock : ℕ
  readWidth : ℕ
  totalClock : ℕ

def dimensionCap (a : ℕ × ℕ) (n : ℕ) : ℕ := a.1*(n+1)^a.2

def expectedInterpreterSteps (a : ClockCoefficients) (cs n size : ℕ) : ℕ :=
  let H := hostEnvelope a.tower n
  let B := 2*clockPolynomial a.request size
  let E := clockPolynomial a.events size * H
  (E+1)*(2*size+H+B^(2*cs)+B^cs+2)^a.trusted

/-- The local clock uses only the short-request bounds. The total clock
also accounts for the recursive tower and classical block work. -/
def instanceClocks (a : ClockCoefficients) (e₀ : ℕ × ℕ) (C cs n size : ℕ) : InstanceClocks :=
  let B := 2*clockPolynomial a.request size
  let R := samplerLocalCap e₀ C (dimensionCap a.dimension n) B
  let W := 2*clockPolynomial a.output (size+hostEnvelope a.tower n)+1
  ⟨B,R,W,3*((3+3*R)*expectedInterpreterSteps a cs n size)⟩

theorem instanceClocks_poly {Γ : Ctx} {n size : Γ.ι → ℕ}
    (a : ClockCoefficients) (e₀ : ℕ × ℕ) (C cs : ℕ) (hn : PolyU Γ n) (hs : Poly Γ size) :
    let clocks i := instanceClocks a e₀ C cs (n i) (size i)
    (Poly Γ fun i => (clocks i).request) ∧ (Poly Γ fun i => (clocks i).localClock) ∧
      (Poly Γ fun i => (clocks i).readWidth) ∧ (Poly Γ fun i => (clocks i).totalClock) := by
  let H := hostEnvelope_poly a.tower hn
  let B := (QL.Poly.const (2 : ℕ)).nat_mul (poly_clockPolynomial a.request hs)
  let D := (QL.Poly.const a.dimension.1).nat_mul (hn.toPoly.nat_succ.nat_pow (.un_const a.dimension.2))
  let R := samplerLocalCap_poly e₀ C D B
  let W := ((QL.Poly.const (2 : ℕ)).nat_mul (poly_clockPolynomial a.output (hs.nat_add H))).nat_succ
  let E := (poly_clockPolynomial a.events hs).nat_mul H
  let base := ((QL.Poly.const (2 : ℕ)).nat_mul hs).nat_add H
  let size' := ((base.nat_add (B.nat_pow (.un_const (2*cs)))).nat_add (B.nat_pow (.un_const cs))).nat_add (.const 2)
  let T := E.nat_succ.nat_mul (size'.nat_pow (.un_const a.trusted))
  exact ⟨B,R,W,(QL.Poly.const 3).nat_mul (((QL.Poly.const 3).nat_add ((QL.Poly.const 3).nat_mul R)).nat_mul T)⟩

theorem instanceClocks_covers {k : ℕ} (i : CappedInstance k) (a : ClockCoefficients)
    {Z O : ℕ}
    (z : Z ≤ clockPolynomial a.request (leafCount i.1.input))
    (o : O ≤ clockPolynomial a.output (leafCount i.1.input + packedClassicalAllowance i))
    (bounds : ∀ {N n m k : ℕ}, 2 ≤ N → n ≤ N → m ≤ 2*N^2 →
      scheduledPlaneEvents N n m k ≤ 2^(a.tower*(2*seedExponent n m k+3*Nat.clog 2 (2*N)))) :
    let n := i.1.origin.conductor.totient
    let size := leafCount i.1.input
    let clocks := instanceClocks a (0,0) 0 0 n size
    2*Z ≤ clocks.request ∧ 2*O+1 ≤ clocks.readWidth ∧
      packedClassicalAllowance i ≤ hostEnvelope a.tower n ∧
      packedInstanceEvents i.1 ≤ hostEnvelope a.tower n := by
  let n := i.1.origin.conductor.totient
  let m := i.1.origin.conductor
  have arith := weakTowerOrigin_arithmetic i.1.origin
  have same : i.1.degree = weakTowerDegree i.1.origin := rfl
  have upper := hostEnvelope_ge bounds arith.1 arith.2.1 arith.2.2
  have allowance : packedClassicalAllowance i ≤ hostEnvelope a.tower n := by
    unfold packedClassicalAllowance
    have h := packedPlane_eventBound_le i.1.origin
    change 2^(chooseBlock n+1)+_ ≤ _
    exact (Nat.add_le_add_left (h.trans (Nat.mul_le_mul_left _ (Nat.le_succ _))) _).trans upper
  refine ⟨Nat.mul_le_mul_left _ z,?_ ,allowance,?_⟩
  · change 2*O+1 ≤ 2*clockPolynomial a.output (leafCount i.1.input + hostEnvelope a.tower n)+1
    refine Nat.add_le_add_right (Nat.mul_le_mul_left _ (o.trans ?_)) _
    unfold clockPolynomial
    gcongr
  · change 2*(scheduledPlaneEvents n i.1.degree m (chooseBlock n)+1) ≤ _
    rw [same]
    exact (Nat.le_add_left ..).trans upper

set_option maxHeartbeats 2400000 in
theorem exists_instanceClocks (k cs : ℕ) :
    ∃ᵈ (a : ClockCoefficients) (F : Tape.Source), ∀ i : CappedInstance k,
      let n := i.1.origin.conductor.totient
      let size := leafCount i.1.input
      let B := 2*clockPolynomial a.request size
      let W := 2*clockPolynomial a.output (size+hostEnvelope a.tower n)+1
      let T := expectedInterpreterSteps a cs n size
      Part3.Samples F.oracle cs i.1.input (packedInstanceRun i.1) ⊤ (dimensionCap a.dimension n) B T ∧
      (packedInstanceRun i.1).Sure (baseAns (2*cs)) (fun out => i.1.valid out ∧ bitSize out < W) := by
  obtain ⟨c,bound⟩ := scheduledPlaneEvents_uniform
  obtain ⟨D,d,dim⟩ := packedInstanceDimension_polynomial k
  obtain ⟨z,E,hz,hE,F,t,samples⟩ := packedTrustedSamples k cs
  obtain ⟨r,hr,rows⟩ := packedClassical_widths k (2*cs)
  obtain ⟨az,leZ⟩ := hz.exists_lt
  obtain ⟨ae,leE⟩ := hE.exists_lt
  obtain ⟨ar,leR⟩ := hr.exists_lt
  let a : ClockCoefficients := ⟨c,(D,d),az,ae,ar,t⟩
  refine ⟨a,F,fun i => ?_⟩
  have az' : z i ≤ clockPolynomial a.request (leafCount i.1.input) := by
    simpa only [a, clockPolynomial, packedWrittenCtx, untoldCtx, zero_add] using (leZ i).le
  have ae' : E i ≤ clockPolynomial a.events (leafCount i.1.input) := by
    simpa only [a, clockPolynomial, packedWrittenCtx, untoldCtx, zero_add] using (leE i).le
  have ao' : r i ≤ clockPolynomial a.output (leafCount i.1.input + packedClassicalAllowance i) := by
    simpa only [a, clockPolynomial, packedClassicalCtx, untoldCtx, Nat.add_comm] using (leR i).le
  obtain ⟨zcap,outcap,allowance,events⟩ := instanceClocks_covers i a az' ao' bound
  have sz : bitSize i.1.input ≤ 2*leafCount i.1.input := length_bitsOf_le _
  refine ⟨(samples i).mono (fun _ => id) (dim i) zcap ?_, fun out occurs => ?_⟩
  · apply Nat.cast_le.2
    simp only [expectedInterpreterSteps, ← Nat.add_assoc]
    have z' := az'.trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))
    have z'' : 2*z i ≤ 2*clockPolynomial a.request (leafCount i.1.input) := zcap
    exact Nat.mul_le_mul
      (Nat.add_le_add_right (Nat.mul_le_mul ae' events) 1)
      (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.add_le_add
        (Nat.add_le_add (Nat.add_le_add sz allowance) (Nat.pow_le_pow_left z' _))
        (Nat.pow_le_pow_left z'' _)) _) _)
  · have short := (rows i).2 out occurs
    exact ⟨short.1, (length_bitsOf_le out).trans_lt (Nat.lt_of_lt_of_le
      (Nat.lt_succ_of_le (Nat.mul_le_mul_left 2 short.2)) outcap)⟩

end SubexponentialFiltration
