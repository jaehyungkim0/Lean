import PrimeFiltration.SmoothTotientTarget
import QL.Data.Arith.Primes
import QL.Data.Sets.Finset
import QL.Comb.Sequence
import QL.Algo.Num.AKS.Check

namespace PrimeFiltration

open QL

/-- Largest prime divisor of a degree, with the convention required for degree one. -/
def degreePrimeCap (n : ℕ) : ℕ :=
  max 2 (n.findGreatest fun q => q.Prime ∧ q ∣ n)

theorem degreePrimeCap_two_le (n : ℕ) : 2 ≤ degreePrimeCap n := le_max_left _ _

theorem degreePrimeCap_le_max (n : ℕ) : degreePrimeCap n ≤ max 2 n :=
  max_le_max_left _ (Nat.findGreatest_le _)

theorem degreePrimeCap_smooth {n : ℕ} (hn : 0 < n) : DegreeSmooth n (degreePrimeCap n) := by
  intro q hq dvd
  have le := Nat.le_findGreatest (P := fun d => d.Prime ∧ d ∣ n)
    (Nat.le_of_dvd hn dvd) ⟨hq,dvd⟩
  exact_mod_cast le.trans (le_max_right 2 _)

theorem degreePrimeCap_le {n b : ℕ} (hb : 2 ≤ b) (smooth : DegreeSmooth n b) :
    degreePrimeCap n ≤ b := by
  let p := n.findGreatest fun q => q.Prime ∧ q ∣ n
  change max 2 p ≤ b
  refine max_le hb ?_
  by_cases h : p = 0
  · simp [h]
  · obtain ⟨hp,dvd⟩ : p.Prime ∧ p ∣ n := Nat.findGreatest_of_ne_zero rfl h
    exact_mod_cast smooth p hp dvd

theorem degreePrimeCap_mono_of_dvd {d n : ℕ} (hn : 0 < n) (dvd : d ∣ n) :
    degreePrimeCap d ≤ degreePrimeCap n :=
  degreePrimeCap_le (degreePrimeCap_two_le n) ((degreePrimeCap_smooth hn).of_dvd dvd)

theorem degreePrimeCap_poly {Γ : Ctx} {n : Γ.ι → ℕ} (hn : PolyU Γ n) :
    PolyU Γ fun i => degreePrimeCap (n i) := by
  let inRange := Γ.ext (fun _ => ℕ) fun i q => q ∈ Finset.range (n i+1)
  have candidate : PolyU inRange (fun j => j.2.1) :=
    PolyU.of_bd Poly.var (hn.bd.weaken.of_le fun j => Nat.le_of_lt_succ (Finset.mem_range.mp j.2.2))
  have good : Poly inRange fun j => j.2.1.Prime ∧ j.2.1 ∣ n j.1 := by
    simp only [Nat.dvd_iff_mod_eq_zero]
    exact candidate.un_prime.and' ((hn.toPoly.weaken.nat_mod candidate.toPoly).eq (.const 0))
  have set := hn.un_succ.finset_range.finset_filter
    (P := fun i q => q.Prime ∧ q ∣ n i) good
  have p : Poly Γ fun i => (n i).findGreatest fun q => q.Prime ∧ q ∣ n i :=
    (set.finset_sup_nat (f := fun _ e => e) .var).congr fun _ => (Nat.findGreatest_eq_sup ..).symm
  exact PolyU.of_bd ((Poly.const 2).nat_max p)
    (((PBd.const 2).add hn.bd).of_le fun i => (degreePrimeCap_le_max (n i)).trans (max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)))

/-- The program can recover the smoothness parameter from the conductor. -/
def totientPrimeCap (m : ℕ) : ℕ :=
  max 2 (m.totient.findGreatest fun q => q.Prime ∧ q ∣ m.totient)

theorem totientPrimeCap_two_le (m : ℕ) : 2 ≤ totientPrimeCap m :=
  le_max_left _ _

theorem totientPrimeCap_le_conductor {m : ℕ} (hm : 2 ≤ m) : totientPrimeCap m ≤ m :=
  max_le hm ((Nat.findGreatest_le _).trans (Nat.totient_le m))

theorem totientPrimeCap_smooth {m : ℕ} [NeZero m] : TotientSmooth m (totientPrimeCap m) := by
  intro q hq dvd
  have le := Nat.le_findGreatest (P := fun d => d.Prime ∧ d ∣ m.totient)
    (Nat.le_of_dvd (Nat.totient_pos.mpr (NeZero.pos m)) dvd) ⟨hq,dvd⟩
  exact_mod_cast le.trans (le_max_right 2 _)

theorem totientPrimeCap_le {m b : ℕ} (hb : 2 ≤ b) (smooth : TotientSmooth m b) :
    totientPrimeCap m ≤ b := by
  let p := m.totient.findGreatest fun q => q.Prime ∧ q ∣ m.totient
  change max 2 p ≤ b
  refine max_le hb ?_
  by_cases h : p = 0
  · simp [h]
  · obtain ⟨hp,dvd⟩ : p.Prime ∧ p ∣ m.totient := Nat.findGreatest_of_ne_zero rfl h
    exact_mod_cast smooth p hp dvd

theorem totientPrimeCap_poly {Γ : Ctx} {m : Γ.ι → ℕ} (hm : PolyU Γ m) (h₂ : ∀ i, 2 ≤ m i) :
    PolyU Γ fun i => totientPrimeCap (m i) := by
  have t := Poly.un_totient hm
  let bound := t.un_succ
  let inRange := Γ.ext (fun _ => ℕ) fun i q => q ∈ Finset.range ((m i).totient+1)
  have candidate : PolyU inRange (fun j => j.2.1) :=
    PolyU.of_bd Poly.var (t.bd.weaken.of_le fun j => Nat.le_of_lt_succ (Finset.mem_range.mp j.2.2))
  have good : Poly inRange fun j => j.2.1.Prime ∧ j.2.1 ∣ (m j.1).totient := by
    simp only [Nat.dvd_iff_mod_eq_zero]
    exact candidate.un_prime.and' ((t.toPoly.weaken.nat_mod candidate.toPoly).eq (.const 0))
  have set := bound.finset_range.finset_filter
    (P := fun i q => q.Prime ∧ q ∣ (m i).totient) good
  have p : Poly Γ fun i => (m i).totient.findGreatest fun q => q.Prime ∧ q ∣ (m i).totient :=
    (set.finset_sup_nat (f := fun _ e => e) .var).congr fun _ => (Nat.findGreatest_eq_sup ..).symm
  exact PolyU.of_bd ((Poly.const 2).nat_max p) (hm.bd.of_le fun i => totientPrimeCap_le_conductor (h₂ i))

end PrimeFiltration
