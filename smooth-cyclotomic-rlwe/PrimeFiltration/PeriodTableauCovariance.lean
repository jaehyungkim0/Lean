import PrimeFiltration.PeriodWrittenTableauSketch
import QL.LinAlg.Field.Rank
import QL.LinAlg.Positive.Sup

namespace PrimeFiltration.OneField
open QL QL.P01 QL.Shape QL.Descent Matrix Module NumberField
open scoped MatrixOrder

/-- The empirical covariance of a batch over an arbitrary number field. -/
noncomputable def tableauCovariance {E I : Type} [Field E] {s : ℕ}
    (f : Fin s → I → E) : Matrix I I E :=
  (s : E)⁻¹ • ∑ l, sqf (f l)

theorem tableauCovariance_map {E I : Type} [Field E] {s : ℕ}
    (f : Fin s → I → E) (v : Place E) :
    (tableauCovariance f).map v = (s : ℝ)⁻¹ • ∑ l, sqf (atPlace v (f l)) := by
  ext a b
  simp [tableauCovariance, Matrix.sum_apply, vecMulVec_apply]

theorem tableauCovariance_nonneg {E I : Type} [Field E] [Fintype I] {s : ℕ}
    (f : Fin s → I → E) : TotLe 0 (tableauCovariance f) := fun v => by
  rw [tableauCovariance_map, Matrix.map_zero _ (map_zero v)]
  exact smul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => (posSemidef_sqf _).nonneg)

theorem tableauCovariance_rank {E I : Type} [Field E] [Fintype I] {s : ℕ}
    (f : Fin s → I → E) (v : Place E) : ((tableauCovariance f).map v).rank ≤ s := by
  classical
  rw [tableauCovariance_map]
  have rank_squares : (∑ l : Fin s, sqf (atPlace v (f l))).rank ≤ s := by
    refine (Finset.le_sum_of_subadditive (rank (R := ℝ)) rank_zero.le rank_add_le Finset.univ _).trans ?_
    simpa using (Finset.univ : Finset (Fin s)).sum_le_card_nsmul _ 1
      (fun l _ => rank_vecMulVec_le (atPlace v (f l)) (atPlace v (f l)))
  let D : Matrix I I ℝ := ∑ l, sqf (atPlace v (f l))
  have scaled : ((s : ℝ)⁻¹ • D).rank ≤ D.rank := by
    simpa using rank_mul_le_right ((s : ℝ)⁻¹ • (1 : Matrix I I ℝ)) D
  exact scaled.trans rank_squares

variable {E I J W α : Type} {κ : α → Type} [Field E] [NumberField E]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype W]
    [Fintype α] [LinearOrder α] [OrderBot α] [∀ a, Fintype (κ a)]

/-- The intrinsic small projected residual and flag covariance bound
delivered by the exact tableau tests. -/
structure IsTableauSketch (C : Calculus E I J W α κ) {s : ℕ}
    (b : ℚ) (B : Matrix I I E) (f : Fin s → I → E) : Prop where
  sup_le : ∀ v : Place E, supForm (C.L.P v) ((tableauCovariance f).map v) ≤ s * (b : ℝ)
  near : ∀ v : Place E,
    NormLe (C.L.T.map v) ((C.proj (B - tableauCovariance f)).map v) ((b : ℝ) / 2^5)

/-- An accepting row batch has the two properties used by the low-rank
iteration. The lift tolerance gives the covariance bound on unit flags. -/
theorem isTableauSketch_of_accept (C : Calculus E I J W α κ) (valid : C.Valid)
    {s : ℕ} {b ρ : ℚ} (hb : 0 < b) (hρsq : ρ^2 ≤ s*b)
    (B : Matrix I I E) (f : Fin s → I → E)
    (near : AbsLe (C.proj (B - tableauCovariance f)) (((b / 2^5 : ℚ) : E) • C.L.T))
    (lift : ∀ l, AbsLe (C.lift₀ (f l)) ((ρ : E) • C.L'.T)) :
    IsTableauSketch C b B f := by
  have hb' : 0 ≤ (s : ℝ) * b := mul_nonneg (Nat.cast_nonneg _) (Rat.cast_nonneg.2 hb.le)
  have sqBound : (ρ : ℝ)^2 ≤ (s : ℝ)*b := by exact_mod_cast hρsq
  refine ⟨fun v => supForm_le hb' fun q hq => ?_, fun v => ?_⟩
  · have sq_le (l : Fin s) : ‖complexValue (atPlace v (f l)) q‖^2 ≤ (s : ℝ)*b :=
      (pow_le_pow_left₀ (norm_nonneg _)
        ((le_supFun (C.L.compact v) _ hq).trans (valid.supFun_le (lift l) v)) 2).trans sqBound
    rw [tableauCovariance_map, hermitianProduct_smul, map_sum, Finset.sum_apply]
    refine inv_mul_le_of_le_mul₀ s.cast_nonneg hb' ?_
    simpa using Finset.sum_le_card_nsmul Finset.univ _ _ fun l _ => sq_le l
  · simpa using (absLe_iff_normLe C.L.totPos (valid.mem_space.1 (valid.proj_mem _))).1 near v

end PrimeFiltration.OneField
