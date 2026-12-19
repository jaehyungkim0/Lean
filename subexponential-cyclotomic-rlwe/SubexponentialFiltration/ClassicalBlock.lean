import QL.Cited.ALNS20.Closed
import QL.Cited.Mic08.Exact
import QL.Algo.Lattice.Rat.Chol

namespace SubexponentialFiltration

open QL QL.HSVP QL.Common Matrix Alg Real
open scoped ENNReal

/-- Run the deterministic DBKZ tours with the exact classical shortest
vector algorithm on every rational block. -/
noncomputable def classicalBlockVector {d m : ℕ} (κ : ℕ) (B : Matrix (Fin d) (Fin m) ℤ)
    (hm : 0 < m) : RatVector d :=
  (dbkzVector κ B hm).value Mic08.exactSVP

theorem exactBlock_isHermite {d k : ℕ} (hk : 1 ≤ k)
    (B : RatMatrix d k) (basis : HasIndependentColumns B) :
    DBKZ.hsvpAns d k (√(k : ℝ)) B (Mic08.exactSVP B) := by
  have h := (sub_HSVP_SVP (n := k) (d := d) (γ := 1) zero_le_one B basis).2
    (Mic08.exactSVP B) (Mic08.exactSVP_sol basis hk)
  simpa only [DBKZ.hsvpAns, one_mul] using h

private theorem blockHermiteBounds (κ : ℕ) :
    1 ≤ √(κ+1 : ℕ) ∧ √(κ+1 : ℕ) ≤ (2 : ℝ)^(κ+1) := by
  constructor
  · apply Real.one_le_sqrt.2
    exact_mod_cast (Nat.succ_pos κ)
  · have h : ((κ+1 : ℕ) : ℝ) ≤ (2 : ℝ)^(κ+1) := by
      exact_mod_cast (Nat.lt_two_pow_self (n := κ+1)).le
    apply le_trans _ h
    apply (Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩)
    have one : (1 : ℝ) ≤ (κ+1 : ℕ) := by exact_mod_cast (Nat.succ_pos κ)
    nlinarith only [one, mul_nonneg (sub_nonneg.mpr one) (show (0 : ℝ) ≤ (κ+1 : ℕ) by positivity)]

set_option maxHeartbeats 1500000 in
theorem classicalBlockVector_poly {Γ : Ctx} {d m κ : Γ.ι → ℕ}
    {B : ∀ i, Matrix (Fin (d i)) (Fin (m i)) ℤ}
    (lt : ∀ i, κ i+1 < m i) (pos : ∀ i, 1 ≤ κ i)
    (hd : PolyU Γ d) (hm : PolyU Γ m) (hk : PolyU Γ fun i => κ i+1)
    (hExp : PBd Γ fun i => 2^(κ i+1)) (hB : Poly Γ B)
    (hb : ∀ i, HasIndependentColumns ((B i).map (↑) : RatMatrix (d i) (m i))) :
    Poly Γ fun i => classicalBlockVector (κ i) (B i) (by have := lt i; omega) := by
  let h i := √(κ i+1 : ℕ)
  have brisk := brisk_dbkzVector (h := h) lt pos (fun i => (blockHermiteBounds (κ i)).1)
    hk (fun i => (blockHermiteBounds (κ i)).2) hm (hk.toPoly.nat_sub (.const 1)) hB hb
  obtain ⟨_, hE, events⟩ := brisk.events
  let ok i (q : RatMatrix (d i) (κ i+1)) := HasIndependentColumns q
  have oracle : Poly (Γ.query (fun i => DBKZ.hsvpSig (d i) (κ i+1)) ok)
      fun j => Mic08.exactSVP j.2.1 :=
    Mic08.poly_exactSVP hd.weaken hk.weaken hExp.weaken Poly.var fun p => p.2.2
  exact brisk.feas.poly_value
    (fun i => (abides_dbkzVector (lt i) (pos i) (blockHermiteBounds (κ i)).1 (hb i)).asks)
    (fun i => exactBlock_isHermite (Nat.succ_pos (κ i))) oracle hE events

set_option maxHeartbeats 1800000 in
/-- For the Hermite estimate one can use the same deterministic block
execution as in the encoding theorem. -/
theorem classicalBlockVector_correct {d m κ : ℕ} {B : Matrix (Fin d) (Fin m) ℤ}
    (lt : κ+1 < m) (pos : 1 ≤ κ)
    (hb : HasIndependentColumns (B.map (↑) : RatMatrix d m)) :
    (HSVPIn m (2 * (√(κ+1 : ℕ))^((m-1 : ℝ)/κ)) d).IsSolution (B.map (↑))
      (classicalBlockVector κ B (by omega)) := by
  let h := √(κ+1 : ℕ)
  let Γ := Ctx.given (fun _ : Unit => B)
  let hn : 0 < m := by omega
  let t : Alg (DBKZ.hsvpSig d (κ+1)) (RatVector d) := dbkzVector κ B hn
  let ans : AllowedAnswers (DBKZ.hsvpSig d (κ+1)) := DBKZ.hsvpAns d (κ+1) h
  have hB : Poly Γ (fun _ => B) := .given
  have brisk : Brisk Γ (fun _ => ans) (fun _ => t) :=
    brisk_dbkzVector (d := fun _ => d) (m := fun _ => m) (κ := fun _ => κ)
      (h := fun _ => h) (y := fun _ => κ+1) (B := fun _ => B)
      (fun _ => lt) (fun _ => pos) (fun _ => (blockHermiteBounds κ).1)
      (Poly.un_const (κ+1)) (fun _ => (blockHermiteBounds κ).2)
      (Poly.un_const m) (.const κ) hB (fun _ => hb)
  obtain ⟨E, _, events⟩ := brisk.events
  have spec := abides_dbkzVector lt pos (blockHermiteBounds κ).1 hb
  have total : t.events (.on ans) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.natCast_ne_top (E ())) (events ())
  have out := Alg.value_spec (t := t) (ans := ans) (O := Mic08.exactSVP)
    (fun q ask => exactBlock_isHermite (Nat.succ_pos κ) q (spec.asks q ask)) total
  exact spec.sure _ out.2

end SubexponentialFiltration
