import SubexponentialFiltration.WrittenShear

namespace SubexponentialFiltration

open QL QL.P01 PrimeFiltration OneField

/-- The translation written by the shear draw is bounded by one
coordinatewise, with a denominator controlled by the aspect and the
grid. The size of the Gaussian vector and flag do not enter the bound. -/
theorem writtenImprovementReduction_shearSize {n r p R : ℕ} (hp : 0 < p) (hR : 0 < R)
    (T : Fin n → Fin n → Fin n → ℚ) (χ u ξ : Fin r → Fin n → ℚ) (a : Fin n) :
    let t := (writtenImprovementReduction p (R : ℚ) T χ u ξ).2.2 a
    t.den ≤ 16*p*R ∧ |t| ≤ 1 := by
  let t := periodDotProduct T ξ u
  let t₀ : Fin n → ℚ := t - fun a => (periodShearInteger t a : ℚ)
  let s := periodShearMesh p (R : ℚ)
  let d := 16*p*R
  have dpos : 0 < d := by dsimp [d]; positivity
  have sEq : s = (1 : ℚ)/(d : ℚ) := by
    simp [s, d, periodShearMesh]
  have den : s.den ≤ d := by
    rw [sEq,one_div,Rat.den_inv, Rat.num_natCast,Int.natAbs_natCast]
    simp [dpos.ne']
  intro out
  have eq : out = s * (round (t₀ a / s) : ℤ) := rfl
  constructor
  · rw [eq]
    have dvd := Rat.mul_den_dvd s ((round (t₀ a / s) : ℤ) : ℚ)
    rw [Rat.den_intCast,mul_one] at dvd
    exact (Nat.le_of_dvd s.den_pos dvd).trans den
  · have reduced := periodShearReduced_mem t a
    have abs0 : |t₀ a| ≤ 1/2 := abs_le.mpr ⟨reduced.1.le,reduced.2⟩
    have sLe : s ≤ 1 := by
      rw [sEq,div_le_one (by positivity)]
      exact_mod_cast dpos
    have diff : |out-t₀ a| ≤ s/2 := periodShearRound_dist hp (Nat.cast_pos.mpr hR) t₀ a
    calc
      |out| = |(out-t₀ a)+t₀ a| := by ring_nf
      _ ≤ |out-t₀ a| + |t₀ a| := abs_add_le .. 
      _ ≤ 1 := by linarith

theorem shearGrid_small {Γ : Ctx} {n p R : Γ.ι → ℕ}
    (hn : PolyU Γ n) (hp : Poly Γ p) (hR : Poly Γ R) :
    Small Γ (fun i => Fin (n i) → ℚ)
      (fun i t => ∀ a, (t a).den ≤ 16*p i*R i ∧ |t a| ≤ 1) := by
  let den := ((QL.Poly.const 16).nat_mul hp).nat_mul hR
  refine (Small.finPi hn.bd (Small.rat den.un_size.bd (.const 0))).mono ?_
  intro i t h a
  exact ⟨(h a).1.trans (Nat.lt_size_self _).le, by simpa using (h a).2⟩

end SubexponentialFiltration
