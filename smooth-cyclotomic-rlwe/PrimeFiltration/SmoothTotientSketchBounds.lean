import PrimeFiltration.SmoothTotientEmbeddingBound
import PrimeFiltration.SmoothTotientWrittenRounding
import PrimeFiltration.SmoothTotientProjectionPrecision

namespace PrimeFiltration

open QL Module Matrix NumberField OneField

/-- A uniform absolute bound for every conjugate of each dual basis vector. -/
theorem smoothTraceDual_place_bound {n : ℕ} {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    (B : Basis (Fin n) ℤ (𝓞 F)) (places : Fin n ≃ Place F) {M : ℝ} (one : 1 ≤ M)
    (short : ∀ (w : Place F) j, |w (B j : F)| ≤ M) (j w : Fin n) :
    let c := B.localizationLocalization ℚ (nonZeroDivisors ℤ) F
    |places w (c.traceDual j)| ≤ (n*M)^n := by
  intro c
  let V := of fun i k => places i (B k : F)
  let A := of fun k i => places i (c.traceDual k)
  have prod : V * A = 1 := by
    have h := realEmbedding_mul_traceDual c places
    simpa only [c,Basis.localizationLocalization_apply] using h
  have b := realEmbedding_inverse_bound B places one (fun i k => short (places k) i) j w
  change |V⁻¹ j w| ≤ _ at b
  rw [Matrix.inv_eq_right_inv prod] at b
  exact b

theorem smoothFactors_width {n r : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (B : Matrix (Fin r) (Fin r) (Fin n → ℚ)) : (smoothFactors T B).length ≤ r := by
  have bound (tail acc : List (Fin r)) :
      (tail.foldl (advancePeriodPivots T B) acc).length ≤ acc.length + tail.length := by
    induction tail generalizing acc with
    | nil => simp
    | cons j tail ih =>
      rw [List.foldl_cons,List.length_cons]
      apply (ih _).trans
      unfold advancePeriodPivots
      split <;> simp
      omega
  simpa only [smoothFactors,tableRecomputedFactors,List.length_ofFn,choosePeriodPivots,List.length_finRange,
    List.length_nil,Nat.zero_add] using bound (List.finRange r) []

end PrimeFiltration
