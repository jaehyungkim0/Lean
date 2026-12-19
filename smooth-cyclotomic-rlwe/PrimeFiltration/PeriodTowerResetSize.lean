import PrimeFiltration.PeriodImprovementQueryShape
import PrimeFiltration.PeriodSchedulerThetaCost

namespace PrimeFiltration.OneField

open QL QL.Approx QL.Boot

/-- Every shear coordinate has denominator bounded by the single
conductor-normalized mesh denominator. -/
theorem periodTowerShear_den {n p Θ : ℕ} (hp : 0 < p) (hΘ : 0 < Θ)
    {q : WrittenShearQuery n} (ok : WrittenImprovementPlaneInput p Θ q) (i : Fin n) :
    (q.2.1 i).den ≤ 16*p*Θ^11 := by
  obtain ⟨_,z,coord⟩ := ok.coord i
  have Q : 0 < 16*p*Θ^11 := by positivity
  apply Rat.den_le_of_mul_eq (z := z) Q
  rw [coord,ok.shear,periodShearMesh]
  push_cast
  have ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne'
  have θ : (Θ : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hΘ.ne'
  field_simp

/-- The shear query fits a bound that depends only on conductor, field
degree and the scheduler call scale. -/
theorem periodTowerShear_small {Γ : Ctx} {p n Θ : Γ.ι → ℕ}
    (hp : Poly Γ p) (hn : PolyU Γ n) (hΘ : Poly Γ Θ)
    (p0 : ∀ i, 0 < p i) (Θ0 : ∀ i, 0 < Θ i) :
    Small Γ (fun i => WrittenShearQuery (n i)) (fun i => WrittenImprovementPlaneInput (p i) (Θ i)) := by
  let Q i := 16*p i*(Θ i)^11
  have q : Poly Γ Q := ((Poly.const 16).nat_mul hp).nat_mul (hΘ.nat_pow (Poly.un_const 11))
  have d := q.un_size.bd
  have coord : Small Γ (fun i => Fin (n i) → ℚ)
      (fun i t => ∀ a, (t a).den ≤ 2^(Q i).size ∧ |t a| ≤ 1) := by
    have entry : Small Γ (fun _ => ℚ) (fun i t => t.den ≤ 2^(Q i).size ∧ |t| ≤ 1) := by
      simpa only [pow_zero] using Small.rat (hn := PBd.const 0) d
    exact Small.finPi hn.bd entry
  let sr i : ℚ := ((Θ i)^11 : ℕ)
  let sx i : ℚ := ((Θ i)^4 : ℕ)
  have hs : Poly Γ sr := (hΘ.nat_pow (Poly.un_const 11)).rat_natCast
  have hx : Poly Γ sx := (hΘ.nat_pow (Poly.un_const 4)).rat_natCast
  refine (hs.small.prod (coord.prod hx.small)).mono ?_
  intro i a ok
  refine ⟨ok.shear,fun j => ⟨?_,(ok.coord j).1⟩,ok.cutoff⟩
  exact (periodTowerShear_den (p0 i) (Θ0 i) ok j).trans (Nat.lt_size_self _).le

end PrimeFiltration.OneField
