import QL.Data.Arith.Primes
import QL.Data.Sets.Finset

namespace PrimeFiltration.OneField

open QL

/-- The input conductor determines one maximum possible step degree. -/
def periodTowerPrimeBound (p : ℕ) : ℕ :=
  max 2 (((p-1)/2).primeFactors.sup id)

theorem periodTowerPrimeBound_ge_two (p : ℕ) : 2 ≤ periodTowerPrimeBound p := le_max_left _ _

theorem periodTowerPrimeBound_le {p b : ℕ} (b2 : 2 ≤ b)
    (bound : ∀ q : ℕ, q.Prime → q ∣ (p-1)/2 → q ≤ b) :
    periodTowerPrimeBound p ≤ b := by
  refine max_le b2 (Finset.sup_le fun q hq => ?_)
  exact bound q (Nat.prime_of_mem_primeFactors hq) (Nat.dvd_of_mem_primeFactors hq)

theorem periodTowerPrimeBound_ge {p q : ℕ} (hp : 2 < p) (hq : q.Prime)
    (div : q ∣ (p-1)/2) : q ≤ periodTowerPrimeBound p := by
  have pos : 0 < (p-1)/2 := by omega
  exact (Finset.le_sup (f := id) ((Nat.mem_primeFactors).2 ⟨hq,div,pos.ne'⟩)).trans (le_max_right _ _)

theorem periodTowerPrimeBound_poly {Γ : Ctx} {p : Γ.ι → ℕ} (hp : PolyU Γ p) :
    PolyU Γ fun i => periodTowerPrimeBound (p i) := by
  let m i := (p i-1)/2
  have hm : Poly Γ m := (hp.toPoly.nat_sub (Poly.const 1)).nat_div (Poly.const 2)
  have factors : Poly Γ fun i => (m i).primeFactorsList :=
    (hm.smallFactors hp).congr fun i => by
      apply List.filter_eq_self.2
      intro q hq
      have le : q ≤ m i := Nat.le_of_dvd
        (Nat.pos_of_ne_zero (fun e => by simp [e] at hq)) (Nat.dvd_of_mem_primeFactorsList hq)
      exact decide_eq_true (le.trans (show m i ≤ p i from by dsimp [m]; omega))
  have set : Poly Γ fun i => (m i).primeFactors := factors.list_toFinset
  have out : Poly Γ fun i => periodTowerPrimeBound (p i) :=
    (Poly.const 2).nat_max (Poly.finset_sup_nat (f := fun _ q => q) set Poly.var)
  refine PolyU.of_bd out ((PBd.const 2).add hp.bd |>.of_le fun i => ?_)
  apply max_le (by omega)
  apply Finset.sup_le
  intro q hq
  have le := Nat.le_of_dvd (Nat.pos_of_ne_zero ((Nat.mem_primeFactors.1 hq).2.2))
    (Nat.dvd_of_mem_primeFactors hq)
  exact le.trans (by omega)

end PrimeFiltration.OneField
