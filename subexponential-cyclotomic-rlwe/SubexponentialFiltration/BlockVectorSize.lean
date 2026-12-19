import SubexponentialFiltration.BlockOutputSize
import SubexponentialFiltration.ChartArithmeticCost

namespace SubexponentialFiltration

open QL Matrix

/-- The set of exact block replies occupies polynomially many written bits
per vector, with a bound independent of the block rank and search time. -/
theorem gramBlockVector_small {Γ : Ctx} {d : Γ.ι → ℕ}
    {G : ∀ i, RatMatrix (d i) (d i)}
    (hd : PolyU Γ d) (hG : Poly Γ G) (pos : ∀ i, 0 < d i) (pd : ∀ i, (G i).PosDef) :
    Small Γ (fun i => Fin (d i) → ℤ)
      (fun i z => ∃ k, z = gramBlockVector k (G i)) := by
  let q (i : Γ.ι) : ℚ :=
    1 + (minorInverseCap (G i) : ℚ) * (8*((d i : ℚ)^(d i))^2*(1+|(G i).det|))
  have side : Poly Γ fun i => (d i : ℚ)^(d i) := hd.toPoly.rat_natCast.rat_pow hd
  have det : Poly Γ fun i => (G i).det := Poly.det (QL.Poly.const (1 : ℚ)) hG (PolyEnum.fin hd)
  have hq : Poly Γ q :=
    (QL.Poly.const (1:ℚ)).rat_add ((minorInverseCap_poly hd hG).rat_natCast.rat_mul
      (((QL.Poly.const (8:ℚ)).rat_mul (side.rat_pow (Poly.un_const 2))).rat_mul
        ((QL.Poly.const (1:ℚ)).rat_add det.rat_abs)))
  refine (Small.finPi hd.bd (Small.int_abs_le hq.rat_ceil)).mono ?_
  intro i z hz j
  obtain ⟨k,rfl⟩ := hz
  have entry : |(gramBlockVector k (G i) j : ℝ)| ≤ (q i : ℝ) := by
    simpa only [q,Rat.cast_add,Rat.cast_mul,Rat.cast_pow,Rat.cast_abs,Rat.cast_natCast,
      Rat.cast_one,Rat.cast_ofNat] using gramBlockVector_entry_bound (k := k) (pos i) (G i) (pd i) j
  have ceil : (q i : ℝ) ≤ (⌈q i⌉ : ℤ) := by exact_mod_cast Int.le_ceil (q i)
  exact_mod_cast entry.trans ceil

end SubexponentialFiltration
