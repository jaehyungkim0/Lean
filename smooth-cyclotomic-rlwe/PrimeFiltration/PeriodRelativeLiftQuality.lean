import PrimeFiltration.PeriodDyadicScaleForm
import QL.LinAlg.Positive.SimDiag
import QL.NumberField.Place.Above

namespace PrimeFiltration.OneField

open QL QL.P01 Matrix Module NumberField
open scoped MatrixOrder

/-- A totally positive integral form bounded by a scalar multiple of a
determinant-one metric forces the scalar to be at least one. -/
theorem periodLiftScale_one_le {E : Type} [Field E] [NumberField E] [IsTotallyReal E]
    (G H : Matrix (Fin 2) (Fin 2) E) (detG : G.det = 1)
    (positive : TotPos H) (integral : ∀ i j, IsIntegral ℤ (H i j))
    {u : ℝ} (hu : 0 < u) (upper : ∀ v : Place E, H.map v ≤ u • G.map v) :
    1 ≤ u := by
  classical
  have hn : IsIntegral ℤ (Algebra.norm ℚ H.det) := Algebra.isIntegral_norm ℚ (IsIntegral.det integral)
  obtain ⟨k,hk⟩ := IsIntegrallyClosed.isIntegral_iff.1 hn
  have val (v : Place E) (M : Matrix (Fin 2) (Fin 2) E) : v M.det = (M.map v).det := RingHom.map_det v M
  have prod : (Algebra.norm ℚ H.det : ℝ) = ∏ v : Place E, v H.det := QL.norm_eq_prod H.det
  have pos : 0 < (Algebra.norm ℚ H.det : ℝ) := by
    rw [prod]
    exact Finset.prod_pos fun v _ => by rw [val v H]; exact (positive v).det_pos
  have one : 1 ≤ (Algebra.norm ℚ H.det : ℝ) := by
    change (k : ℚ) = Algebra.norm ℚ H.det at hk
    have kr : (k : ℝ) = (Algebra.norm ℚ H.det : ℝ) := by exact_mod_cast hk
    rw [← kr] at pos ⊢
    have kpos : 0 < k := by exact_mod_cast pos
    exact_mod_cast (show 1 ≤ k by omega)
  by_contra! h
  have vpos (v : Place E) : 0 ≤ v H.det := by rw [val v H]; exact (positive v).det_pos.le
  have vlt (v : Place E) : v H.det < 1 := by
    have m := (positive v).posSemidef.det_mono (upper v)
    rw [Matrix.det_smul, ← val v G, detG, map_one, mul_one, Fintype.card_fin] at m
    exact (val v H).trans_le m |>.trans_lt (pow_lt_one₀ hu.le h two_ne_zero)
  let v₀ : Place E := Classical.arbitrary _
  have tails : (∏ v ∈ Finset.univ.erase v₀, v H.det) ≤ 1 := calc
    _ ≤ ∏ _v ∈ Finset.univ.erase v₀, (1 : ℝ) :=
      Finset.prod_le_prod₀ (fun v _ => vpos v) (fun v _ => (vlt v).le)
    _ = 1 := by simp
  have all_lt : (∏ v : Place E, v H.det) < 1 := by
    calc
      (∏ v : Place E, v H.det) =
          v₀ H.det * ∏ v ∈ Finset.univ.erase v₀, v H.det :=
        (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v₀)).symm
      _ ≤ v₀ H.det * 1 := mul_le_mul_of_nonneg_left
        tails (vpos v₀)
      _ < 1 := by simpa only [mul_one] using vlt v₀
  rw [prod] at one
  exact (one.trans_lt all_lt).false

end PrimeFiltration.OneField
