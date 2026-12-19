import SubexponentialFiltration.ContinuedFraction
import Mathlib.Data.Nat.Log

namespace SubexponentialFiltration

private def cfTail (q : ℚ) : ℚ := (Int.fract q)⁻¹

private theorem cfTail_den_le (q : ℚ) : (cfTail q).den ≤ q.den := by
  have fden : (Int.fract q).den = q.den := Rat.sub_intCast_den _ _
  by_cases zero : Int.fract q = 0
  · simpa only [cfTail,zero,inv_zero,Rat.den_zero] using (show 1 ≤ q.den from q.pos)
  · rw [cfTail,Rat.den_inv_of_ne_zero zero]
    have numpos : 0 ≤ (Int.fract q).num := Rat.num_nonneg.mpr (Int.fract_nonneg q)
    have numlt : (Int.fract q).num < q.den := by
      have h := Int.fract_lt_one q
      rw [← Rat.num_div_den (Int.fract q), fden, div_lt_one (by exact_mod_cast q.pos)] at h
      exact_mod_cast h
    omega

private theorem cfTail2_den {q : ℚ} (hq : 1 < q.den) :
    2 * (cfTail (cfTail q)).den ≤ q.den := by
  let f := Int.fract q
  have d : f.den = q.den := Rat.sub_intCast_den _ _
  have fne : f ≠ 0 := by
    intro z
    rw [z,Rat.den_zero] at d
    omega
  have fp : 0 < f := lt_of_le_of_ne (Int.fract_nonneg _) (Ne.symm fne)
  have a0 := Rat.num_pos.mpr fp
  have a1 : f.num < q.den := by
    have h := Int.fract_lt_one q
    change f < 1 at h
    rw [← Rat.num_div_den f,d,div_lt_one (by exact_mod_cast q.pos)] at h
    exact_mod_cast h
  have td : (cfTail q).den = f.num.natAbs := Rat.den_inv_of_ne_zero fne
  by_cases small : 2 * f.num ≤ q.den
  · have h := cfTail_den_le (cfTail q)
    rw [td] at h
    omega
  · have invlt : cfTail q < 2 := by
      change f⁻¹ < 2
      rw [← Rat.num_div_den f,inv_div,d,div_lt_iff₀ (by exact_mod_cast a0)]
      exact_mod_cast (show (q.den : ℤ) < 2*f.num by omega)
    have invge : 1 ≤ cfTail q := by
      change 1 ≤ f⁻¹
      rw [← Rat.num_div_den f,inv_div,d,le_div_iff₀ (by exact_mod_cast a0),one_mul]
      exact_mod_cast a1.le
    have floor : ⌊cfTail q⌋ = 1 := Int.floor_eq_iff.mpr ⟨by exact invge,by norm_num; exact invlt⟩
    have g : Int.fract (cfTail q) = ((q.den : ℚ) - f.num) / f.num := by
      rw [Int.fract,floor,Int.cast_one]
      change f⁻¹-1 = _
      have equ : f⁻¹ = (q.den : ℚ) / f.num := calc
        _ = ((f.num : ℚ) / f.den)⁻¹ := congrArg Inv.inv (Rat.num_div_den f).symm
        _ = _ := by rw [inv_div,d]
      rw [equ,sub_div]
      congr 1
      exact (div_self (by exact_mod_cast a0.ne')).symm
    by_cases zero : Int.fract (cfTail q) = 0
    · change 2 * ((Int.fract (cfTail q))⁻¹).den ≤ q.den
      rw [zero,inv_zero,Rat.den_zero]
      exact hq
    · have den : (Int.fract (cfTail q)).den = f.num.natAbs :=
        (Rat.sub_intCast_den _ _).trans td
      have num : (Int.fract (cfTail q)).num = (q.den : ℤ) - f.num := by
        have h := Rat.num_div_den (Int.fract (cfTail q))
        conv_rhs at h => rw [g]
        have cast : (f.num.natAbs : ℚ) = (f.num : ℚ) := by
          exact congrArg (fun z : ℤ => (z : ℚ)) (Int.natAbs_of_nonneg a0.le)
        rw [den,cast] at h
        have nz : (f.num : ℚ) ≠ 0 := by exact_mod_cast a0.ne'
        have e := (div_left_inj' nz).mp h
        exact_mod_cast e
      rw [show cfTail (cfTail q) = (Int.fract (cfTail q))⁻¹ from rfl,
        Rat.den_inv_of_ne_zero zero,num]
      omega

private theorem ratConvergent_integral {q : ℚ} (hq : q.den = 1) (j : ℕ) :
    ratConvergent q j = q := by
  nth_rw 1 2 [← (Rat.den_eq_one_iff q).mp hq]
  have zero (i : ℕ) : ratConvergent 0 i = 0 := by
    induction i with
    | zero => simp [ratConvergent]
    | succ i ih => simp [ratConvergent,ih]
  cases j <;> simp [ratConvergent,zero]

/-- The computed convergents stabilize in at most two iterations per
bit of the denominator. -/
theorem ratConvergent_stabilizes (b : ℕ) (q : ℚ) (h : q.den < 2^b) (j : ℕ) :
    ratConvergent q (2*b+j) = ratConvergent q (2*b) := by
  induction b generalizing q j with
  | zero => simp at h
  | succ b ih =>
    by_cases one : q.den = 1
    · rw [ratConvergent_integral one,ratConvergent_integral one]
    · have pos := q.pos
      have big : 1 < q.den := by omega
      have d : (cfTail (cfTail q)).den < 2^b := by
        rw [pow_succ] at h
        have l := cfTail2_den big
        omega
      have x := ih (cfTail (cfTail q)) d j
      rw [show 2*(b+1)+j = (2*b+j)+1+1 by omega,
        show 2*(b+1) = (2*b)+1+1 by omega]
      simp only [ratConvergent]
      exact congrArg (fun a : ℚ => (⌊q⌋ : ℚ) + ((⌊cfTail q⌋ : ℚ) + a⁻¹)⁻¹) x

/-- Explicit logarithmic search bound for rational reconstruction. -/
theorem recoverResidue_log_complete {z m H : ℤ} {q : ℚ}
    (hm : 2*H^2 < m) (hq : FitsResidue z m H q) :
    recoverResidue (2*(m.toNat.log2+1)+1) z m H = some q := by
  have m0 : 0 < m := by nlinarith
  obtain ⟨j,hj⟩ := residue_has_convergent (by exact_mod_cast q.pos) hq.2.1 hq.1 hm hq.2.2
  have d : ((z : ℚ)/m).den ≤ m.toNat := by
    have hd := Rat.den_dvd z m
    rw [Rat.divInt_eq_div] at hd
    have hh := Int.le_of_dvd m0 hd
    omega
  let b := m.toNat.log2+1
  have hmNat : m.toNat ≠ 0 := by omega
  have db : ((z : ℚ)/m).den < 2^b :=
    d.trans_lt ((Nat.log2_lt hmNat).mp (Nat.lt_succ_self _))
  apply recoverResidue_complete hm hq
  rw [Int.cast_natCast] at hj
  rw [Rat.num_div_den] at hj
  by_cases little : j ≤ 2*b
  · exact ⟨j,by omega,hj⟩
  · refine ⟨2*b,by omega,?_⟩
    have eq := ratConvergent_stabilizes b ((z : ℚ)/m) db (j-2*b)
    rw [show 2*b+(j-2*b) = j by omega] at eq
    simpa only [← eq] using hj

end SubexponentialFiltration
