import PrimeFiltration.SmoothTotientFiltrationForward

namespace SubexponentialFiltration

open QL QL.P01 QL.Shape QL.Approx QL.Boot PrimeFiltration Matrix Module NumberField OneField

/-- Answer the forwarded plane requests of exact filtration using a concrete plane service. -/
noncomputable def smoothFiltrationRun {p cap n δ : ℕ} [NeZero p]
    {K : Type} [Field K] [NumberField K] {F : IntermediateField ℚ K} [IsTotallyReal F]
    [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]
    (h : ParOk (primePowerCalibration cap p (n+1), δ, periodExactTolerance (n+1)))
    (θ : Basis (Fin (n+1)) ℚ F) (T : Fin (n+1) → Fin (n+1) → Fin (n+1) → ℚ)
    {e : ℕ} (C : Matrix (Fin e) (Fin (n+1)) ℤ) (x : WrittenLattice (n+1) δ)
    (service : ∀ q : SmoothPlaneQuery p cap (n+1),
      Alg SamplingAndCoins ((smoothPlaneSig p cap (n+1)).Answer q)) :
    Alg SamplingAndCoins (List (List (List ℤ))) :=
  (smoothFiltrationForward h θ T C x).answer service

theorem smoothFiltrationRun_sure {p cap n δ : ℕ} [NeZero p] {K : Type}
    [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K] {ζ : K}
    {F : IntermediateField ℚ K} [IsTotallyReal F] [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]
    (ok : ParOk (primePowerCalibration cap p (n+1), δ, periodExactTolerance (n+1)))
    (hz : IsPrimitiveRoot ζ p) (B : Basis (Fin (n+1)) ℤ (𝓞 F))
    (C : Matrix (Fin (hz.powerBasis ℚ).dim) (Fin (n+1)) ℤ)
    (cols : ∀ j, ∑ k, (C k j : K) * ζ^k.val = ((B j : F) : K))
    (short : ∀ (v : Place F) j, |v (B j : F)| ≤ (p : ℝ)) (degree : n+1 ≤ p)
    {T : Fin (n+1) → Fin (n+1) → Fin (n+1) → ℚ}
    (hT : IsMultiplicationTable (B.localizationLocalization ℚ (nonZeroDivisors ℤ) F) T)
    (U : LatData F (Fin δ)) (x : WrittenLattice (n+1) δ)
    (enc : IsEncodingOf (B.localizationLocalization ℚ (nonZeroDivisors ℤ) F) x U.lat)
    (v₀ : Place F) (ans : AllowedAnswers SamplingAndCoins)
    (service : ∀ q : SmoothPlaneQuery p cap (n+1),
      Alg SamplingAndCoins ((smoothPlaneSig p cap (n+1)).Answer q))
    (sound : ∀ q, (service q).Sure ans
      (smoothPlaneCorrect (B.localizationLocalization ℚ (nonZeroDivisors ℤ) F) q)) :
    let θ := B.localizationLocalization ℚ (nonZeroDivisors ℤ) F
    (smoothFiltrationRun ok θ T C x service).Sure ans (IsFiltrationOver θ x U.lat) :=
  (smoothFiltrationForward_abides ok hz B C cols short degree hT U x enc v₀ ans).sure.answer sound

end SubexponentialFiltration
