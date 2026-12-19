import PrimeFiltration.PeriodTowerForwardContract

namespace PrimeFiltration.OneField

open QL QL.P01 QL.Approx QL.Boot
open scoped ENNReal

set_option maxHeartbeats 1300000 in
/-- Each valid forwarded query is one call with the same reply type.
A law inclusion on the reached calls suffices to compare expected events. -/
theorem periodTowerForward_events {p n Θ k D : ℕ} {α : Type}
    {t : Alg (WrittenImprovementSig n) α}
    {ans : AllowedAnswers (WrittenImprovementSig n)} {L : Laws (WrittenImprovementSig n)}
    {L' : Laws (SamplingAndCoins ⊞ periodTowerSig k)}
    (pp : p.Prime) (odd : 2 < p) (pos : 0 < n) (dvd : n ∣ (p-1)/2)
    (pow : IsPow2 (Θ : ℚ)) (quality : periodTowerQuality p (periodTowerPrimeBound p) ≤ Θ)
    (depth : periodTowerDepth n = k)
    (good : (L.fn (1 : (WrittenImprovementSig n).Query → ℝ≥0∞)).Good ans)
    (asks : t.Asks ans (WrittenImprovementCalls p Θ D))
    (left : ∀ q : SamplingAndCoins.Query, L' (.inl q) ⊆ L (.inl q))
    (right : ∀ q : WrittenShearQuery n, ∀ h : (periodTowerForwardData p Θ q).Valid,
      L' (.inr ⟨periodTowerForwardData p Θ q, h, depth⟩) ⊆ L (.inr q)) :
    (t.subst (periodTowerForward p Θ k)).events L' ≤ t.events L := by
  simp only [Alg.events, Alg.wp_subst]
  refine Alg.wp_mono_fn good le_rfl fun q reached f => ?_
  have dom := asks q reached
  cases q with
  | inl q =>
    rw [periodTowerForward_inl]
    change 1 + (⨆ μ ∈ L' (.inl q), ∑' a, μ a * f a) ≤ 1 + (⨆ μ ∈ L (.inl q), ∑' a, μ a * f a)
    exact add_le_add_right (biSup_mono (f := fun μ => ∑' a, μ a * f a) (left q)) 1
  | inr q =>
    have valid := periodTowerForwardData_valid pp odd pos dvd pow quality dom
    rw [periodTowerForward_inr q ⟨valid,depth⟩]
    change 1 + (⨆ μ ∈ L' (.inr ⟨periodTowerForwardData p Θ q, valid, depth⟩), ∑' a, μ a * f a) ≤
      1 + (⨆ μ ∈ L (.inr q), ∑' a, μ a * f a)
    exact add_le_add_right (biSup_mono (f := fun μ => ∑' a, μ a * f a) (right q valid)) 1

end PrimeFiltration.OneField
