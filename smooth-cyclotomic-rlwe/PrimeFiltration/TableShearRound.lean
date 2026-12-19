import PrimeFiltration.TableEmbeddingTrial
import PrimeFiltration.PeriodImprovementMesh

namespace PrimeFiltration

open QL QL.Descent QL.RankTwo OneField Module NumberField

/-- The written shear grid uses the ambient conductor in its mesh and
the actual integral basis in its decoding. -/
theorem tableShearRound_spec {m n r : ℕ} [NeZero m]
    {F : Type} [Field F] [NumberField F] {θ : Basis (Fin n) ℚ F}
    (row : ∀ v : Place F, ∑ j, |v (θ j)| ≤ (m : ℝ))
    (hr : 0 < r) (x : Fin n → ℚ) :
    let t := θ.equivFun.symm x
    let t' := θ.equivFun.symm (periodShearRound m (r : ℚ) x)
    TotLe (((2/3 : ℚ) : F) • gram (r : ℚ) t) (gram (r : ℚ) t') ∧
      TotLe (gram (r : ℚ) t') (((3/2 : ℚ) : F) • gram (r : ℚ) t) := by
  intro t t'
  have hR : (0 : ℚ) < r := Nat.cast_pos.2 hr
  have hRR : (0 : ℝ) < r := Nat.cast_pos.2 hr
  have hm : 0 < m := NeZero.pos m
  have mR : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have Q := Nat.mul_pos (Nat.mul_pos (by decide : 0 < 16) hm) hr
  apply periodShearGramComparison hR
  intro v
  have eq : t' = θ.equivFun.symm (roundedEntry (16*m*r) x) :=
    congrArg θ.equivFun.symm (periodShearRound_eq_entry hm hr x)
  have b := tableEntryMeshError row v (16*m*r) Q x
  have e : |v t - v t'| ≤ (m : ℝ)/(2*(16*m*r : ℕ)) := by
    rw [abs_sub_comm, eq]
    exact b
  push_cast
  rw [abs_mul, abs_of_pos hRR]
  refine (mul_le_mul_of_nonneg_left e hRR.le).trans ?_
  push_cast
  field_simp
  nlinarith

end PrimeFiltration
