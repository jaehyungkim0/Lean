import PrimeFiltration.PeriodLatticeRoundingTest
import PrimeFiltration.PeriodLatticeRoundingLaw
import QL.Text.Alg.Ask.Sampling

namespace PrimeFiltration.OneField
open QL
open scoped ENNReal

/-- The query for one rounding attempt on a written majorant. -/
def writtenLatticeRoundingQuery {n r D : ℕ} (p : ℕ) (T : Fin n → Fin n → Fin n → ℚ)
    (E : Fin D → Fin r → Fin n → ℚ) (a G : Matrix (Fin r) (Fin r) (Fin n → ℚ))
    (c : Fin r → Fin n → ℚ) : SamplingInstance :=
  periodLatticeSampler p T E a ((latticeRoundingWidth p n : ℚ) • G) c false

/-- Decode the sample and apply the exact written acceptance test. -/
noncomputable def writtenLatticeRoundingOutput {n r D k : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (E : Fin D → Fin r → Fin n → ℚ) (L : Fin k → Fin k → Fin r → ℚ)
    (cap : Matrix (Fin k) (Fin k) (Fin n → ℚ)) (c : Fin r → Fin n → ℚ) (y : Fin D → ℤ) :
    Option (Fin r → Fin n → ℚ) := by
  classical
  exact let x := periodLatticeAnswer T E y
    if periodRoundingAccept T L cap c x then some x else none

/-- A bounded attempt using one Gaussian-oracle call. -/
noncomputable def writtenLatticeRoundingAlg {n r D k : ℕ} (p : ℕ)
    (T : Fin n → Fin n → Fin n → ℚ) (E : Fin D → Fin r → Fin n → ℚ)
    (a G : Matrix (Fin r) (Fin r) (Fin n → ℚ)) (c : Fin r → Fin n → ℚ)
    (L : Fin k → Fin k → Fin r → ℚ) (cap : Matrix (Fin k) (Fin k) (Fin n → ℚ)) :
    Alg SamplingAndCoins (Option (Fin r → Fin n → ℚ)) :=
  (sample (writtenLatticeRoundingQuery p T E a G c)).bind fun y =>
    Alg.step [] (writtenLatticeRoundingOutput T E L cap c y)

theorem writtenLatticeRoundingQuery_poly {Γ : Ctx} {n r D p : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {E : ∀ i, Fin (D i) → Fin (r i) → Fin (n i) → ℚ}
    {a G : ∀ i, Matrix (Fin (r i)) (Fin (r i)) (Fin (n i) → ℚ)}
    {c : ∀ i, Fin (r i) → Fin (n i) → ℚ}
    (hn : PolyU Γ n) (hr : PolyU Γ r) (hD : PolyU Γ D) (hp : Poly Γ p) (hT : Poly Γ T)
    (hE : Poly Γ E) (ha : Poly Γ a) (hG : Poly Γ G) (hc : Poly Γ c) :
    Poly Γ fun i => writtenLatticeRoundingQuery (p i) (T i) (E i) (a i) (G i) (c i) := by
  have coeff : Poly Γ fun i => (latticeRoundingWidth (p i) (n i) : ℚ) := by
    unfold latticeRoundingWidth
    poly
  have width : Poly Γ fun i => (latticeRoundingWidth (p i) (n i) : ℚ) • G i := by
    apply Poly.lam (PolyEnum.fin hr)
    apply Poly.lam (PolyEnum.fin hr).weaken
    apply Poly.lam (PolyEnum.fin hn).weaken.weaken
    simp only [Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
    exact coeff.weaken.weaken.weaken.rat_mul
      (((hG.weaken.weaken.weaken.app Poly.var.weaken.weaken).app Poly.var.weaken).app Poly.var)
  exact periodLatticeSampler_poly hn hr hD hp hT hE ha width hc (Poly.const false)

theorem writtenLatticeRoundingOutput_poly {Γ : Ctx} {n r D k : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {E : ∀ i, Fin (D i) → Fin (r i) → Fin (n i) → ℚ}
    {L : ∀ i, Fin (k i) → Fin (k i) → Fin (r i) → ℚ}
    {cap : ∀ i, Matrix (Fin (k i)) (Fin (k i)) (Fin (n i) → ℚ)}
    {c : ∀ i, Fin (r i) → Fin (n i) → ℚ} {y : ∀ i, Fin (D i) → ℤ}
    (hn : PolyU Γ n) (hr : PolyU Γ r) (hD : PolyU Γ D) (hk : PolyU Γ k) (hT : Poly Γ T)
    (hE : Poly Γ E) (hL : Poly Γ L) (hcap : Poly Γ cap) (hc : Poly Γ c) (hy : Poly Γ y) :
    Poly Γ fun i => writtenLatticeRoundingOutput (T i) (E i) (L i) (cap i) (c i) (y i) := by
  classical
  have answer := periodLatticeAnswer_poly hn hr hD hT hE hy
  exact Poly.ite' (periodRoundingAccept_poly hn hr hk hT hL hcap hc answer) answer.some Poly.none

theorem writtenLatticeRoundingAlg_feas {Γ : Ctx} {n r D k p : Γ.ι → ℕ} (cs : ℕ)
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {E : ∀ i, Fin (D i) → Fin (r i) → Fin (n i) → ℚ}
    {a G : ∀ i, Matrix (Fin (r i)) (Fin (r i)) (Fin (n i) → ℚ)}
    {c : ∀ i, Fin (r i) → Fin (n i) → ℚ}
    {L : ∀ i, Fin (k i) → Fin (k i) → Fin (r i) → ℚ}
    {cap : ∀ i, Matrix (Fin (k i)) (Fin (k i)) (Fin (n i) → ℚ)}
    (hn : PolyU Γ n) (hr : PolyU Γ r) (hD : PolyU Γ D) (hk : PolyU Γ k)
    (hp : Poly Γ p) (hT : Poly Γ T) (hE : Poly Γ E) (ha : Poly Γ a) (hG : Poly Γ G)
    (hc : Poly Γ c) (hL : Poly Γ L) (hcap : Poly Γ cap) :
    Feas Γ (fun _ => baseAns cs) fun i =>
      writtenLatticeRoundingAlg (p i) (T i) (E i) (a i) (G i) (c i) (L i) (cap i) := by
  unfold writtenLatticeRoundingAlg
  exact (Feas.sample (cs := cs) (writtenLatticeRoundingQuery_poly hn hr hD hp hT hE ha hG hc)).bind
    (Feas.step [] (writtenLatticeRoundingOutput_poly hn.weaken hr.weaken hD.weaken hk.weaken
      hT.weaken hE.weaken hL.weaken hcap.weaken hc.weaken Poly.var))

end PrimeFiltration.OneField
