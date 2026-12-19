import PrimeFiltration.PrimePowerTowerInterface
import PrimeFiltration.PeriodTowerForward

namespace PrimeFiltration

open QL QL.Approx QL.Boot OneField

def primePowerTowerForwardData {d : ℕ} (p m Θ : ℕ) (q : WrittenShearQuery d) :
    PrimePowerTowerPlaneData :=
  ⟨d, (p, m), Θ, q.2.1⟩

theorem primePowerTowerForwardData_poly {Γ : Ctx} {p m d Θ : Γ.ι → ℕ}
    {q : ∀ i, WrittenShearQuery (d i)}
    (hp : Poly Γ p) (hm : Poly Γ m) (hd : PolyU Γ d) (hΘ : Poly Γ Θ) (hq : Poly Γ q) :
    Poly Γ fun i => primePowerTowerForwardData (p i) (m i) (Θ i) (q i) :=
  Poly.sigma_mk (τ := fun _ d => (ℕ × ℕ) × ℕ × (Fin d → ℚ))
    hd.toPoly ((hp.mk hm).mk (hΘ.mk hq.snd.fst))

theorem primePowerTowerForwardData_query {p m d Θ : ℕ} {q : WrittenShearQuery d}
    (hq : WrittenImprovementPlaneInput m Θ q) :
    (primePowerTowerForwardData p m Θ q).query = q := by
  rcases q with ⟨r,t,x⟩
  exact Prod.ext hq.shear.symm (Prod.ext rfl hq.cutoff.symm)

theorem primePowerTowerForwardData_valid {p m d Θ : ℕ} {q : WrittenShearQuery d}
    (prime : p.Prime) (odd : 2 < p) (conductor : ∃ a : ℕ, m = p ^ (a + 1))
    (dpos : 0 < d) (dvd : d ∣ m.totient / 2)
    (pow : IsPow2 (Θ : ℚ)) (quality : primePowerTowerQuality m p ≤ Θ)
    (hq : WrittenImprovementPlaneInput m Θ q) :
    (primePowerTowerForwardData p m Θ q).Valid := by
  exact ⟨prime, odd, conductor, dpos, dvd, pow,
    (primePowerTowerQuality_ge m p).trans quality, quality,
    primePowerTowerForwardData_query (p := p) hq ▸ hq⟩

/-- The encoded reset request is bounded using only the new call
parameters, independently of the size of the preceding shear. -/
theorem primePowerTowerReset_bounded {Γ : Ctx} {p m d Θ : Γ.ι → ℕ}
    (hp : Poly Γ p) (hm : Poly Γ m) (hd : PolyU Γ d) (hΘ : Poly Γ Θ)
    (mpos : ∀ i, 0 < m i) (Θpos : ∀ i, 0 < Θ i) :
    ∃ B, PBd Γ B ∧ ∀ i (w : PrimePowerTowerPlaneData), w.basePrime = p i →
      w.conductor = m i → w.1 = d i → w.scale = Θ i → w.Valid → 1 + leafCount w ≤ B i := by
  let P i := WrittenImprovementPlaneInput (n := d i) (m i) (Θ i)
  let Δ := Γ.ext (fun i => WrittenShearQuery (d i)) P
  have small := periodTowerShear_small hm hd hΘ mpos Θpos
  have hw : Poly Δ fun i => primePowerTowerForwardData (p i.1) (m i.1) (Θ i.1) i.2.1 :=
    primePowerTowerForwardData_poly hp.weaken hm.weaken hd.weaken hΘ.weaken Poly.var
  obtain ⟨B, hB, b⟩ := hw.leafCount.of_ext small
  refine ⟨fun i => 1 + B i, (PBd.const 1).add hB, fun i w eqp eqm eqd eqΘ val => ?_⟩
  rcases w with ⟨d', ⟨p', m'⟩, Θ', t⟩
  change p' = p i at eqp
  change m' = m i at eqm
  change Θ' = Θ i at eqΘ
  change d' = d i at eqd
  subst p' m' d' Θ'
  exact Nat.add_le_add_left (b i (writtenImprovementPlaneQuery (Θ i) t) val.reset) 1

/-- A plane subroutine forwards its valid written shear to the
prime-power tower oracle. The sampling interface is passed through. -/
noncomputable def primePowerTowerForward {d : ℕ} (p m Θ k : ℕ)
    (q : (WrittenImprovementSig d).Query) :
    Alg (SamplingAndCoins ⊞ primePowerTowerSig k) ((WrittenImprovementSig d).Answer q) := by
  classical
  cases q with
  | inl q => exact Alg.ask (S := SamplingAndCoins ⊞ primePowerTowerSig k) (.inl q)
  | inr q =>
    let w := primePowerTowerForwardData p m Θ q
    exact if h : w.Valid ∧ periodTowerDepth d = k then
      Alg.ask (S := SamplingAndCoins ⊞ primePowerTowerSig k) (.inr (⟨w, h⟩ : PrimePowerTowerQuery k))
    else Alg.pure (.inr 0)

theorem primePowerTowerForward_inr {p m d Θ k : ℕ} (q : WrittenShearQuery d)
    (h : (primePowerTowerForwardData p m Θ q).Valid ∧ periodTowerDepth d = k) :
    primePowerTowerForward p m Θ k (.inr q) =
      Alg.ask (S := SamplingAndCoins ⊞ primePowerTowerSig k)
        (.inr (⟨primePowerTowerForwardData p m Θ q, h⟩ : PrimePowerTowerQuery k)) := by
  unfold primePowerTowerForward
  simp [h]
  rfl

end PrimeFiltration
