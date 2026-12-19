import PrimeFiltration.PeriodTableauCovariance
import PrimeFiltration.ProjectionRecurrence

namespace PrimeFiltration.OneField
open QL QL.Descent Matrix Module NumberField
open scoped MatrixOrder

variable {E I J W α : Type} {κ : α → Type} [Field E] [NumberField E]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype W]
    [Fintype α] [LinearOrder α] [OrderBot α] [∀ a, Fintype (κ a)]
    (C : Calculus E I J W α κ)

/-- The residual and weighted covariance at a given point of the low-rank
iteration over the presented field. -/
abbrev tableauSum (K : Matrix I I E) (A : ℕ → Matrix I I E) (i : ℕ) :=
  projectionRecurrence (C.proj.restrictScalars ℚ) K A i

/-- The next covariance to sketch is the initial shifted metric plus twice
the current projected residual. -/
def tableauToSketch (K : Matrix I I E) (A : ℕ → Matrix I I E) (i : ℕ) :=
  K + (2 : ℚ) • (tableauSum C K A i).1

/-- Quantitative invariants of the accepted low-rank iteration. -/
structure TableauSumInv (s : ℕ) (b : ℚ) (K : Matrix I I E)
    (A : ℕ → Matrix I I E) (i : ℕ) : Prop where
  residual_symm : (tableauSum C K A i).1.IsSymm
  residual_le : ∀ v : Place E, NormLe (C.L.T.map v) ((tableauSum C K A i).1.map v) ((b : ℝ) / 2^5)
  covariance_nonneg : TotLe 0 (tableauSum C K A i).2
  covariance_rank : ∀ v : Place E, ((tableauSum C K A i).2.map v).rank ≤ i*s
  covariance_sup : ∀ v : Place E, supForm (C.L.P v) ((tableauSum C K A i).2.map v) ≤
    (1 - 1 / 2^i) * ((s : ℝ) * b)

omit [DecidableEq I] [DecidableEq J] [Fintype W] [Fintype α] [LinearOrder α] [OrderBot α] in
theorem tableauSum_zero (K : Matrix I I E) (A : ℕ → Matrix I I E) (s : ℕ) {b : ℚ} (hb : 0 ≤ b) :
    TableauSumInv C s b K A 0 := by
  refine ⟨isSymm_zero, ?_, .refl _, ?_, ?_⟩
  · intro v
    simpa [tableauSum, projectionRecurrence] using (NormLe.zero (C.L.T.map v)).mono
      (σ := (b : ℝ) / 2^5) (by positivity)
  · intro v
    simp [tableauSum, projectionRecurrence]
  · intro v
    apply supForm_le
    · simp
    · intro p _
      simp [tableauSum, projectionRecurrence]

omit [DecidableEq I] [DecidableEq J] [Fintype W] [Fintype α] [LinearOrder α] [OrderBot α] in
/-- The residual invariant keeps the next covariance in the range required
by the written sketch, starting from the comparison bounds for (K_1). -/
theorem TableauSumInv.toSketch_between {s i : ℕ} {b : ℚ} {K : Matrix I I E}
    {A : ℕ → Matrix I I E} (inv : TableauSumInv C s b K A i) (hb : 0 ≤ b)
    (lo : ∀ v : Place E, ((b : ℝ)/12) • C.L.T.map v ≤ K.map v)
    (hi : ∀ v : Place E, K.map v ≤ (2*(b : ℝ)/3) • C.L.T.map v) (v : Place E) :
    ((tableauToSketch C K A i).map v).PosSemidef ∧
      (tableauToSketch C K A i).map v ≤ (b : ℝ) • C.L.T.map v := by
  let T := C.L.T.map v
  let W := (tableauSum C K A i).1.map v
  have map_eq : (tableauToSketch C K A i).map v = K.map v + (2 : ℝ) • W := by
    ext a c
    simp [tableauToSketch, W, Rat.smul_def, map_ofNat]
  obtain ⟨W_le, neg_W_le⟩ := (normLe_iff (C.L.totPos v) (inv.residual_symm.map v)).1 (inv.residual_le v)
  have nonneg : 0 ≤ (b : ℝ) • T := smul_nonneg (Rat.cast_nonneg.2 hb) (C.L.totPos v).posSemidef.nonneg
  rw [map_eq]
  refine ⟨nonneg_iff_posSemidef.1 ?_, ?_⟩
  · linear_combination (norm := (apply le_of_eq; module)) lo v + (2 : ℝ) • neg_W_le + (1/48 : ℝ) • nonneg
  · linear_combination (norm := (apply le_of_eq; module)) hi v + (2 : ℝ) • W_le + (13/48 : ℝ) • nonneg

set_option maxHeartbeats 900000 in
/-- An exact accepting step preserves the residual bound, nonnegativity,
rank bound and flag covariance bound over an arbitrary totally real field. -/
theorem TableauSumInv.step (valid : C.Valid)
    {s i : ℕ} {b : ℚ} (hb : 0 ≤ b) {K : Matrix I I E} {A : ℕ → Matrix I I E}
    (inv : TableauSumInv C s b K A i) {f : Fin s → I → E}
    (cov : A i = tableauCovariance f) (accepted : IsTableauSketch C b (tableauToSketch C K A i) f) :
    TableauSumInv C s b K A (i+1) := by
  let H := (tableauSum C K A i).2
  let D := tableauCovariance f
  let w : ℝ := 1 / 2 ^ (i+1)
  have w0 : 0 ≤ w := by dsimp [w]; positivity
  have residual : (tableauSum C K A (i+1)).1 = C.proj (tableauToSketch C K A i - D) := by
    simp only [tableauSum, tableauToSketch, projectionRecurrence, LinearMap.restrictScalars_apply, cov, D]
  have covMap (v : Place E) : (tableauSum C K A (i+1)).2.map v = H.map v + w • D.map v := by
    ext a c
    simp [tableauSum, projectionRecurrence, cov, H, D, w, Rat.smul_def, map_ofNat]
  refine ⟨residual ▸ valid.mem_space.1 (valid.proj_mem _), ?_, ?_, ?_, ?_⟩
  · intro v
    rw [residual]
    exact accepted.near v
  · intro v
    rw [covMap, Matrix.map_zero _ (map_zero v)]
    exact add_nonneg (by simpa only [H, Matrix.map_zero _ (map_zero v)] using inv.covariance_nonneg v)
      (smul_nonneg w0 (by simpa only [D, Matrix.map_zero _ (map_zero v)] using tableauCovariance_nonneg f v))
  · intro v
    have scaled : (w • D.map v).rank ≤ (D.map v).rank := by
      simpa using rank_mul_le_right (w • (1 : Matrix I I ℝ)) (D.map v)
    have rank_new : (w • D.map v).rank ≤ s := scaled.trans (tableauCovariance_rank f v)
    rw [covMap, Nat.add_mul, one_mul]
    exact (rank_add_le _ _).trans (add_le_add (inv.covariance_rank v) rank_new)
  · intro v
    refine supForm_le (mul_nonneg ?_ (mul_nonneg s.cast_nonneg (Rat.cast_nonneg.2 hb))) fun q hq => ?_
    · exact sub_nonneg.mpr (div_le_one_of_le₀ (one_le_pow₀ one_le_two) (by positivity))
    have old := (le_supForm (C.L.compact v) _ hq).trans (inv.covariance_sup v)
    have new := (le_supForm (C.L.compact v) _ hq).trans (accepted.sup_le v)
    rw [covMap, map_add, Pi.add_apply, hermitianProduct_smul]
    calc _ ≤ (1 - 1 / 2 ^ i) * ((s : ℝ) * b) + w * ((s : ℝ) * b) := by gcongr
         _ = _ := by dsimp [w]; field_simp; ring

end PrimeFiltration.OneField
