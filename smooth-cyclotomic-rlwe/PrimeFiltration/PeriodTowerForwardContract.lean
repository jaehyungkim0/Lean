import PrimeFiltration.PeriodTowerForward
import PrimeFiltration.PeriodTowerSemantics
import PrimeFiltration.ReachedQueryFeas

namespace PrimeFiltration.OneField

open QL QL.Approx QL.Boot QL.P01

theorem periodTowerForward_inl {p n Θ k : ℕ} (q : SamplingAndCoins.Query) :
    periodTowerForward (n := n) p Θ k (.inl q) =
      Alg.ask (S := SamplingAndCoins ⊞ periodTowerSig k) (Sum.inl q) := rfl

theorem periodTowerForward_sure {p n Θ k D cs power : ℕ}
    (pp : p.Prime) (odd : 2 < p) (pos : 0 < n) (dvd : n ∣ (p-1)/2)
    (pow : IsPow2 (Θ : ℚ)) (quality : periodTowerQuality p (periodTowerPrimeBound p) ≤ Θ)
    (depth : periodTowerDepth n = k)
    (size : ∀ q : PeriodTowerPlaneData, ∀ h : q.Valid, ∀ a : WrittenPlaneReply q.1,
      periodTowerDataCorrect q h a → writtenPlaneAnswers q.1 power q.query a)
    (q : (WrittenImprovementSig n).Query) (domain : WrittenImprovementCalls p Θ D q) :
    (periodTowerForward p Θ k q).Sure ((baseAns cs).add (periodTowerCorrect k))
      (((baseAns cs).add (writtenPlaneAnswers n power)) q) := by
  cases q with
  | inl q =>
    rw [periodTowerForward_inl]
    exact Alg.Sure.ask fun _ h => h
  | inr q =>
    have valid := periodTowerForwardData_valid pp odd pos dvd pow quality domain
    rw [periodTowerForward_inr q ⟨valid,depth⟩]
    apply Alg.Sure.ask
    intro a correct
    have s := size (periodTowerForwardData p Θ q) valid a correct
    rw [periodTowerForwardData_query domain] at s
    exact s

theorem periodTowerForward_event {p n Θ k D : ℕ}
    (pp : p.Prime) (odd : 2 < p) (pos : 0 < n) (dvd : n ∣ (p-1)/2)
    (pow : IsPow2 (Θ : ℚ)) (quality : periodTowerQuality p (periodTowerPrimeBound p) ≤ Θ)
    (depth : periodTowerDepth n = k)
    (q : (WrittenImprovementSig n).Query) (domain : WrittenImprovementCalls p Θ D q) :
    (periodTowerForward p Θ k q).Event := by
  cases q with
  | inl q =>
    rw [periodTowerForward_inl]
    exact trivial
  | inr q =>
    rw [periodTowerForward_inr q ⟨periodTowerForwardData_valid pp odd pos dvd pow quality domain,depth⟩]
    exact trivial

end PrimeFiltration.OneField
