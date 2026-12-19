import SubexponentialFiltration.BinaryProducts
import QL.P01.MajorRules

namespace SubexponentialFiltration

open QL QL.P01 QL.Shape NumberField PrimeFiltration OneField

/-- The final rational check on a majorant returned by the binary ascent
certifies a one-sided bound on every saturated line of the input plane. -/
theorem planeValueCertificate {n D : ℕ} {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    (θ : Module.Basis (Fin n) ℚ F) (U : LatData F (Fin 2)) (hD : 0 < D)
    (a : WrittenNormalizedMajorant n (writtenShapeRank (D • ω 2 1))) {X S : ℚ}
    (hX : 1 ≤ X) (good : (U.weylN (D • ω 2 1)).IsMajorized
      (decodeWeylMajorant θ ⟨D • ω 2 1,a⟩).2)
    (accept : a.2.2 ≤ X^D*S) :
    ∀ W : U.lat.Saturated, moduleRank W.1 = 1 →
      U.lat.metric.degree W.1 ≤ Real.log (X : ℝ)/2 + Real.log (S : ℝ)/(2*D) := by
  intro W rk
  have cert := LatData.rule_weak (by decide : 0 < (1 : ℕ)) (by decide : (1 : ℕ) < 2) good rk
  have hp : (0 : ℝ) < a.2.2 := by
    have : 0 < (decodeWeylMajorant θ ⟨D • ω 2 1,a⟩).2.s := good.s_pos
    exact Rat.cast_pos.mpr this
  have pos : (0 : ℝ) < X := Rat.cast_pos.mpr (zero_lt_one.trans_le hX)
  have le : (a.2.2 : ℝ) ≤ (X : ℝ)^D*S := by exact_mod_cast accept
  have spos : (0 : ℝ) < S := pos_of_mul_pos_right (hp.trans_le le) (by positivity)
  have log := Real.log_le_log hp le
  rw [Real.log_mul (by positivity) spos.ne', Real.log_pow] at log
  change 2*(D : ℝ)*U.lat.metric.degree W.1 ≤ Real.log (a.2.2 : ℝ) at cert
  have h : (0 : ℝ) < 2*(D : ℝ) := by positivity
  have hi := (le_div_iff₀ h).2 (by linarith only [cert,log] :
    U.lat.metric.degree W.1 * (2*(D : ℝ)) ≤ (D : ℝ)*Real.log (X : ℝ)+Real.log (S : ℝ))
  refine hi.trans_eq ?_
  field_simp

end SubexponentialFiltration
