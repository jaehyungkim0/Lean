import SubexponentialFiltration.PackedDimension
import SubexponentialFiltration.SamplerCutoff

namespace SubexponentialFiltration

open QL QL.Sampler

/-- Integer upper cutoff for the local runner. It can be computed in
binary using the dimension and bit-length bounds. -/
def samplerLocalCap (e₀ : ℕ × ℕ) (C D B : ℕ) : ℕ :=
  2*(max (stepsOf C B * units D) (stepsOf e₀.2 B * units D ^ e₀.1)+1)

theorem samplerLocalCap_ge (e₀ : ℕ × ℕ) (C D B : ℕ) :
    2*needBound e₀ C D B ≤ samplerLocalCap e₀ C D B := by
  have tt : IntLat.TT C D ((8*B)^3) ≤ (stepsOf C B * units D : ℕ) := by
    calc
      _ = ((8*B)^3 : ℕ)^C * IntLat.TT 0 D 1 := by
        simp [IntLat.TT,mul_comm]
      _ ≤ ((8*B)^3 : ℕ)^C * units D := by
        gcongr
        exact IntLat.TT_le_units D
      _ = _ := by rw [stepsOf,pow_mul]; norm_cast
  exact Nat.mul_le_mul_left 2 (Nat.add_le_add_right (max_le_max_right _ (Nat.ceil_le.2 tt)) _)

theorem samplerLocalCap_poly {Γ : Ctx} {D B : Γ.ι → ℕ}
    (e₀ : ℕ × ℕ) (C : ℕ) (hD : Poly Γ D) (hB : Poly Γ B) :
    Poly Γ (fun i => samplerLocalCap e₀ C (D i) (B i)) := by
  have e := (((QL.Poly.un_const 33).un_mul (hD.un_size.un_pow 2)).un_div (.const 8)).un_add (.un_const (2^15))
  have unit := (QL.Poly.const 2).nat_pow e
  have scaled (c : ℕ) : Poly Γ (fun i => stepsOf c (B i)) :=
    ((QL.Poly.const 8).nat_mul hB).nat_pow (.un_const (3*c))
  exact (QL.Poly.const 2).nat_mul (((scaled C).nat_mul unit).nat_max
    ((scaled e₀.2).nat_mul (unit.nat_pow (.un_const e₀.1)))).nat_succ

theorem polynomialDimension_units {N D C d : ℕ} (pos : 0 < N) (bound : D ≤ C*(N+1)^d) :
    units D ≤ 2^((33*(C.size+d+1)^2+2^15)*(Nat.clog 2 (2*N))^2) := by
  let l := Nat.clog 2 (2*N)
  have hN := Nat.le_pow_clog (show 1 < 2 by decide) (2*N)
  have lpos : 0 < l := by
    change 2*N ≤ 2^l at hN
    by_contra! z
    rw [show l = 0 by omega,pow_zero] at hN
    omega
  have written : D ≤ 2^(C.size+l*d) := by
    rw [pow_add,pow_mul]
    exact bound.trans (Nat.mul_le_mul C.lt_size_self.le (Nat.pow_le_pow_left ((by omega : N+1 ≤ 2*N).trans hN) _))
  have bits := Nat.size_le_size written
  rw [Nat.size_pow] at bits
  have low : C.size+l*d+1 ≤ (C.size+d+1)*l := by
    have c := Nat.le_mul_of_pos_right (C.size+1) lpos
    nlinarith
  have sq : D.size ^ 2 ≤ (C.size+d+1)^2*l^2 :=
    (Nat.pow_le_pow_left (bits.trans low) _).trans_eq (mul_pow ..)
  unfold units unitsExp
  apply Nat.pow_le_pow_right two_pos
  change 33*D.size^2/8+2^15 ≤ (33*(C.size+d+1)^2+2^15)*l^2
  calc
    _ ≤ 33*((C.size+d+1)^2*l^2)+2^15 :=
      Nat.add_le_add_right ((Nat.div_le_self ..).trans (Nat.mul_le_mul_left _ sq)) _
    _ ≤ _ := by
      rw [add_mul,mul_assoc]
      exact Nat.add_le_add le_rfl (Nat.le_mul_of_pos_right _ (Nat.pow_pos lpos))

end SubexponentialFiltration
