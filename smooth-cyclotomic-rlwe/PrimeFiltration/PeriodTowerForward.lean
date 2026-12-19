import PrimeFiltration.PeriodTowerInterface
import PrimeFiltration.PeriodImprovementCalls

namespace PrimeFiltration.OneField

open QL QL.Approx QL.Boot

def periodTowerForwardData {n : ℕ} (p Θ : ℕ) (q : WrittenShearQuery n) : PeriodTowerPlaneData :=
  ⟨n,p,Θ,q.2.1⟩

theorem periodTowerForwardData_poly {Γ : Ctx} {p n Θ : Γ.ι → ℕ}
    {q : ∀ i, WrittenShearQuery (n i)}
    (hp : Poly Γ p) (hn : PolyU Γ n) (hΘ : Poly Γ Θ) (hq : Poly Γ q) :
    Poly Γ fun i => periodTowerForwardData (p i) (Θ i) (q i) :=
  Poly.sigma_mk (τ := fun _ d => ℕ × ℕ × (Fin d → ℚ)) hn.toPoly (hp.mk (hΘ.mk hq.snd.fst))

theorem periodTowerForwardData_query {p n Θ : ℕ} {q : WrittenShearQuery n}
    (hq : WrittenImprovementPlaneInput p Θ q) :
    (periodTowerForwardData p Θ q).query = q := by
  rcases q with ⟨r,t,x⟩
  exact Prod.ext hq.shear.symm (Prod.ext rfl hq.cutoff.symm)

theorem periodTowerQuality_ge {p B : ℕ} (_hp : 0 < p) : p ≤ periodTowerQuality p B := by
  exact (Nat.le_self_pow (n := 40) (by decide) p).trans
    ((Nat.le_mul_of_pos_left _ (Nat.two_pow_pos 224)).trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)))

theorem periodTowerForwardData_valid {p n Θ : ℕ} {q : WrittenShearQuery n}
    (prime : p.Prime) (odd : 2 < p) (positive : 0 < n) (dvd : n ∣ (p-1)/2)
    (pow : IsPow2 (Θ : ℚ)) (quality : periodTowerQuality p (periodTowerPrimeBound p) ≤ Θ)
    (hq : WrittenImprovementPlaneInput p Θ q) :
    (periodTowerForwardData p Θ q).Valid := by
  exact ⟨prime,odd,positive,dvd,pow,(periodTowerQuality_ge prime.pos).trans quality,quality,
    periodTowerForwardData_query hq ▸ hq⟩

/-- Supply the actual recursive oracle query on the child plane. A
malformed query may be answered arbitrarily, since the scheduler's query
domain theorem excludes it. -/
noncomputable def periodTowerForward {n : ℕ} (p Θ k : ℕ) (q : (WrittenImprovementSig n).Query) :
    Alg (SamplingAndCoins ⊞ periodTowerSig k) ((WrittenImprovementSig n).Answer q) := by
  classical
  cases q with
  | inl q => exact Alg.ask (S := SamplingAndCoins ⊞ periodTowerSig k) (Sum.inl q)
  | inr q =>
    let w := periodTowerForwardData p Θ q
    exact if h : w.Valid ∧ periodTowerDepth n = k then
      Alg.ask (S := SamplingAndCoins ⊞ periodTowerSig k) (Sum.inr (⟨w,h⟩ : PeriodTowerQuery k))
    else Alg.pure (.inr 0)

theorem periodTowerForward_inr {p n Θ k : ℕ} (q : WrittenShearQuery n)
    (h : (periodTowerForwardData p Θ q).Valid ∧ periodTowerDepth n = k) :
    periodTowerForward p Θ k (.inr q) =
      Alg.ask (S := SamplingAndCoins ⊞ periodTowerSig k) (Sum.inr (⟨periodTowerForwardData p Θ q,h⟩ : PeriodTowerQuery k)) := by
  unfold periodTowerForward
  simp [h]; rfl

end PrimeFiltration.OneField
