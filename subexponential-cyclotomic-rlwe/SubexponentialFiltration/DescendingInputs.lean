import SubexponentialFiltration.DescendingTable
import SubexponentialFiltration.AscendingTable
import SubexponentialFiltration.StageCalibration

namespace SubexponentialFiltration

open QL QL.P01 QL.Shape QL.Square PrimeFiltration OneField Module NumberField

theorem descentTarget_monotone {P c : ℕ} {Z : ℚ} (hZ : 1 ≤ Z) :
    Monotone (descentTarget P c · Z) := by
  intro i j h
  unfold descentTarget
  have hz : Z^i ≤ Z^j := pow_le_pow_right₀ hZ h
  have hq : descentEnvelope P c i ≤ descentEnvelope P c j := by
    unfold descentEnvelope
    gcongr
  exact mul_le_mul hz (by exact_mod_cast hq) (Nat.cast_nonneg _) (by positivity)

theorem descendingInputs {n P c J l : ℕ} {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    {θ : Basis (Fin n) ℚ F} {U : LatData F (Fin 2)} {Z X : ℚ} {S : ℕ → ℚ}
    {initial rows : BinaryRows n} (hl : l ≤ J) (hZ : 1 ≤ Z)
    (asc : AscendingRows θ U X S (J+1) initial)
    (desc : DescendingRows θ U Z P c J l initial rows)
    (cap : ∀ k ≤ l, (2*k ≤ l ∨ J < 2*k) → X^(2*k)*S k ≤ descentTarget P c (2*l) Z) :
    ∀ a ≤ l, let k := 2*(l-a)
    let A := binaryRowRead rows k
    (U.weylN (k • ω 2 1)).IsMajorized (decodeWeylMajorant θ ⟨_,A⟩).2 ∧
      A.2.2 ≤ descentTarget P c (2*l) Z := by
  intro a ha k A
  by_cases e : k ≤ l ∨ J < k
  · have eq := desc.2 k e
    change (U.weylN (k • ω 2 1)).IsMajorized
      (decodeWeylMajorant θ ⟨_,binaryRowRead rows k⟩).2 ∧
      (binaryRowRead rows k).2.2 ≤ descentTarget P c (2*l) Z
    rw [eq]
    have old := asc (l-a) (by omega)
    exact ⟨old.1,old.2.trans (cap (l-a) (by omega) e)⟩
  · push Not at e
    have new := desc.1 k e.1 e.2
    refine ⟨new.1,new.2.le.trans ?_⟩
    exact descentTarget_monotone hZ (by omega : k ≤ 2*l)

theorem binaryDescent_rankBound {l : ℕ} (a : Path (l • ω 2 1) (l • ω 2 1)) :
    writtenShapeRank a.shape ≤ 2*l+1 := by
  rw [(binaryDescendShape a).2,binaryShapeRank_twist]
  omega

end SubexponentialFiltration
