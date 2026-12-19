import PrimeFiltration.PeriodFrameInverseWritten
import QL.P01.Form.Integral
import QL.LinAlg.Positive.Order

namespace PrimeFiltration.OneField

open QL Matrix NumberField
open scoped MatrixOrder

variable {F : Type} [Field F] {r : ℕ}

/-- A form integral on a full pulled lattice is integral on the original
lattice after inverse congruence. -/
theorem periodFormUnpull_integral [NumberField F] (N : HermitianLattice F (Fin r)) [N.Full]
    (R H : Matrix (Fin r) (Fin r) F) (inj : Function.Injective R.mulVec)
    (hh : (N.pull R inj).IsIntegralForm H) :
    N.HasIntegralValues (R⁻¹ᵀ * (H * R⁻¹)) := by
  let I := R⁻¹
  have unit : IsUnit R.det := (isUnit_iff_isUnit_det R).1 (mulVec_injective_iff_isUnit.1 inj)
  have mem (x : Fin r → F) (hx : x ∈ N.carrierModule) :
      I *ᵥ x ∈ (N.pull R inj).carrierModule := by
    apply mem_preimageUnder.2
    rw [mulVec_mulVec, mul_nonsing_inv _ unit, one_mulVec]
    exact hx
  intro x hx y hy
  rw [← Matrix.mul_assoc, form_pull]
  exact hh.val _ (mem x hx) _ (mem y hy)

private theorem periodFormUnpull_cancel (R G : Matrix (Fin r) (Fin r) F)
    (inj : Function.Injective R.mulVec) {v : Place F} (s : ℝ) :
    (R⁻¹.map v)ᵀ * (s • (Rᵀ * (G * R)).map v) * (R⁻¹.map v) = s • G.map v := by
  have unit : IsUnit R.det := (isUnit_iff_isUnit_det R).1 (mulVec_injective_iff_isUnit.1 inj)
  have right : R.map v * R⁻¹.map v = 1 := by
    rw [← Matrix.map_mul (f := v), mul_nonsing_inv _ unit, Matrix.map_one v (map_zero v) (map_one v)]
  simp only [Matrix.map_mul (f := v), Matrix.transpose_map, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  rw [right, mul_one, ← Matrix.mul_assoc (R⁻¹.map v)ᵀ (R.map v)ᵀ,
    ← transpose_mul, right, transpose_one, Matrix.one_mul]

/-- Both real matrix comparisons transfer exactly through the inverse
congruence constructed by the written routine. -/
theorem periodFormUnpull_order (R G H : Matrix (Fin r) (Fin r) F) (inj : Function.Injective R.mulVec)
    (v : Place F) {s t : ℝ}
    (lo : s • (Rᵀ * (G * R)).map v ≤ H.map v)
    (hi : H.map v ≤ t • (Rᵀ * (G * R)).map v) :
    s • G.map v ≤ (R⁻¹ᵀ * (H * R⁻¹)).map v ∧
      (R⁻¹ᵀ * (H * R⁻¹)).map v ≤ t • G.map v := by
  have unpull : (R⁻¹ᵀ * (H * R⁻¹)).map v =
      (R⁻¹.map v)ᵀ * H.map v * (R⁻¹.map v) := by
    simp only [Matrix.map_mul (f := v), Matrix.transpose_map, Matrix.mul_assoc]
  rw [unpull]
  exact ⟨by simpa only [transpose_transpose, periodFormUnpull_cancel R G inj] using
      Matrix.conj_mono lo (R⁻¹.map v)ᵀ,
    by simpa only [transpose_transpose, periodFormUnpull_cancel R G inj] using
      Matrix.conj_mono hi (R⁻¹.map v)ᵀ⟩

end PrimeFiltration.OneField
