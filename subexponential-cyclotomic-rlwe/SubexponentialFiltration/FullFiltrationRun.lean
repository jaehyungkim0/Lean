import SubexponentialFiltration.FullPlane
import SubexponentialFiltration.FiltrationRun

namespace SubexponentialFiltration

open QL QL.P01 QL.Shape QL.Approx QL.Boot PrimeFiltration OneField NumberField Module Matrix
open scoped ENNReal

/-- Use the arbitrary-conductor plane solver as the scheduler's plane
oracle. The coordinate and filtration logic is the verified real-field
scheduler. -/
noncomputable def fullRealFiltration [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]
    {m n r N₀ : ℕ} [NeZero m] {K : Type} [Field K] [NumberField K]
    {F : IntermediateField ℚ K} [IsTotallyReal F]
    (ok : ParOk (primePowerCalibration (schedulerCap fullPlaneExponent m) m (n+1),r,periodExactTolerance (n+1)))
    (θ : Basis (Fin (n+1)) ℚ F) (T : Fin (n+1) → Fin (n+1) → Fin (n+1) → ℚ)
    (C : Matrix (Fin N₀) (Fin (n+1)) ℤ) (one : Fin (n+1) → ℚ) (x : WrittenLattice (n+1) r) :
    Alg SamplingAndCoins (List (List (List ℤ))) :=
  smoothFiltrationRun ok θ T C x fun q =>
    fullPlaneReply m (chooseBlock m.totient) C T one (writtenImprovementPlaneQuery q.1.1 q.1.2)

set_option maxHeartbeats 4700000 in
theorem fullRealFiltration_sure [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound] [SphereFacts]
    {m n r : ℕ} [NeZero m] (mLarge : 3 ≤ m) (hn : n+1 ≤ m.totient)
    {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {m} ℚ K] {ζ : K}
    {F : IntermediateField ℚ K} [IsTotallyReal F]
    (ok : ParOk (primePowerCalibration (schedulerCap fullPlaneExponent m) m (n+1),r,periodExactTolerance (n+1)))
    (root : IsPrimitiveRoot ζ m) (B : Basis (Fin (n+1)) ℤ (𝓞 F))
    (C : Matrix (Fin (root.powerBasis ℚ).dim) (Fin (n+1)) ℤ)
    (cols : ∀ j, (∑ i, (C i j : K)*ζ^i.val) = ((B j : F) : K))
    (short : ∀ (v : Place F) i, |v (B i : F)| ≤ m)
    {T : Fin (n+1) → Fin (n+1) → Fin (n+1) → ℚ}
    (hT : IsMultiplicationTable (B.localizationLocalization ℚ (nonZeroDivisors ℤ) F) T)
    (one : Fin (n+1) → ℚ) (hOne : (B.localizationLocalization ℚ (nonZeroDivisors ℤ) F).equivFun.symm one = 1)
    (v₀ : Place F) (U : LatData F (Fin r)) (x : WrittenLattice (n+1) r)
    (hx : IsEncodingOf (B.localizationLocalization ℚ (nonZeroDivisors ℤ) F) x U.lat)
    (ans : AllowedAnswers SamplingAndCoins) :
    let θ := B.localizationLocalization ℚ (nonZeroDivisors ℤ) F
    (fullRealFiltration (m := m) ok θ T C one x).Sure ans (IsFiltrationOver θ x U.lat) := by
  intro θ
  apply smoothFiltrationRun_sure ok root B C cols short (hn.trans (Nat.totient_le _)) hT U x hx v₀ ans
  intro q
  have hB (i : Fin (n+1)) : (B i : F) = θ i := by
    exact (Basis.localizationLocalization_apply ..).symm
  have plane := fullPlaneAttempt_spec (k := chooseBlock m.totient) mLarge hn root B hB C cols short
    hT one hOne v₀ q.2.1 q.1.2
  apply Alg.Sure.retry
  intro a trace
  apply (Alg.Sure.of_top plane.1) _ trace a rfl

end SubexponentialFiltration
