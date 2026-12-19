import PrimeFiltration.SmoothTotientCap
import QL.Data.Index.List

namespace PrimeFiltration

open QL

/-- The power-coordinate width in the promised Gram array supplies a unary
bound on the conductor, even for a subfield of very small degree. -/
theorem conductor_le_two_totient_sq (m : ℕ) : m ≤ 2*m.totient^2 := by
  have h : ∀ n, (if 2 ∣ n then n else 2*n) ≤ 2*n.totient^2 := by
    apply induction_on_primes
    · simp
    · decide
    intro p n prime prev
    by_cases e : p = 2
    · subst p
      simp only [dvd_mul_right, ite_true]
      by_cases hd : 2 ∣ n
      · rw [Nat.totient_mul_of_prime_of_dvd Nat.prime_two hd]
        rw [ite_eq_left hd] at prev
        nlinarith only [prev, sq_nonneg (n.totient : ℤ)]
      · rw [Nat.totient_mul_of_prime_of_not_dvd Nat.prime_two hd]
        rw [ite_eq_right hd] at prev
        simpa only [show (2-1 : ℕ) = 1 by decide, one_mul] using prev
    · have hp : ¬2 ∣ p := fun d => e ((Nat.prime_dvd_prime_iff_eq Nat.prime_two prime).mp d).symm
      have factor : p ≤ (p-1)^2 := by
        have h := prime.two_le
        have g := Nat.sub_add_cancel (by omega : 1 ≤ p)
        nlinarith [Nat.mul_self_le_mul_self (by omega : 2 ≤ p-1)]
      have eq : (2 ∣ p*n) ↔ 2 ∣ n :=
        ⟨fun d => (Nat.prime_two.dvd_mul.mp d).resolve_left hp,fun d => dvd_mul_of_dvd_right d _⟩
      have le := Nat.totient_super_multiplicative p n
      rw [Nat.totient_prime prime] at le
      have upper : p*(2*n.totient^2) ≤ 2*(p*n).totient^2 := by
        calc
          _ ≤ (p-1)^2*(2*n.totient^2) := Nat.mul_le_mul_right _ factor
          _ = 2*((p-1)*n.totient)^2 := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le _)
      by_cases hn : 2 ∣ n
      · rw [ite_eq_left (eq.mpr hn)]
        rw [ite_eq_left hn] at prev
        exact (Nat.mul_le_mul_left p prev).trans upper
      · rw [ite_eq_right (fun h => hn (eq.mp h)),show 2*(p*n) = p*(2*n) by ring]
        rw [ite_eq_right hn] at prev
        exact (Nat.mul_le_mul_left p prev).trans upper
  exact (by split_ifs <;> omega : m ≤ if 2 ∣ m then m else 2*m).trans (h m)

theorem smoothTotientInput_conductor_poly {Γ : Ctx} {data : Γ.ι → SmoothTotientInput}
    (h : Poly Γ data)
    (width : ∀ i, (((data i).2.2.2.2.getD 0 []).getD 0 []).length = (data i).1.totient) :
    PolyU Γ fun i => (data i).1 := by
  have row := (h.snd.snd.snd.snd.list_getD (.const 0) (.const [])).list_getD (.const 0) (.const [])
  have ht : PolyU Γ fun i => (data i).1.totient :=
    row.un_length.congr fun i => congrArg UnaryNumber.mk (width i)
  exact PolyU.of_bd h.fst (((Poly.un_const 2).un_mul (ht.un_pow 2)).bd.of_le fun i =>
    conductor_le_two_totient_sq (data i).1)

end PrimeFiltration
