import PrimeFiltration.PeriodBirdDeterminantCost
import PrimeFiltration.PeriodCalculusMetricCost

namespace PrimeFiltration.OneField
open QL QL.Shape QL.Weyl Matrix Module NumberField

/-- Reconstruct a rectangular metric using polynomial-size rational
matrix powers for the flag minors. -/
noncomputable def periodRectangularMetricUniform {n δ r g : ℕ}
    (T : Fin n → Fin n → Fin n → ℚ) (G : Matrix (Fin δ) (Fin δ) (Fin n → ℚ))
    (γ : Fin r → Matrix (Fin δ) (Fin g) ℚ) (inverse : Matrix (Fin r) (Fin r) ℚ) (m : ℕ) :
    Matrix (Fin r) (Fin r) (Fin n → ℚ) :=
  periodRationalPullback
    (fun a b => RankOne.periodPowCoeff T (periodBirdDetCoeff T (periodRationalPullback G (γ a) (γ b))) m)
    inverse inverse

theorem periodRectangularMetricUniform_poly {Γ : Ctx} {n δ r m g : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {G : ∀ i, Matrix (Fin (δ i)) (Fin (δ i)) (Fin (n i) → ℚ)}
    {γ : ∀ i, Fin (r i) → Matrix (Fin (δ i)) (Fin (g i)) ℚ}
    {inverse : ∀ i, Matrix (Fin (r i)) (Fin (r i)) ℚ}
    (hn : PolyU Γ n) (hd : PolyEnum Γ fun i => Fin (δ i)) (hr : PolyEnum Γ fun i => Fin (r i))
    (hg : PolyU Γ g) (hm : PolyU Γ m) (hT : Poly Γ T)
    (hG : Poly Γ G) (hγ : Poly Γ γ) (hInv : Poly Γ inverse) :
    Poly Γ fun i => periodRectangularMetricUniform (T i) (G i) (γ i) (inverse i) (m i) := by
  let en := PolyEnum.fin hn
  apply periodRationalPullback_poly en hr hr _ hInv hInv
  apply Poly.lam hr
  apply Poly.lam hr.weaken
  let Δ := (Γ.all fun i => Fin (r i)).all fun u => Fin (r u.1)
  have a : Poly Δ fun u => u.1.2.1 := Poly.var.weaken
  have b : Poly Δ fun u => u.2.1 := Poly.var
  have pulled := periodRationalPullback_poly en.weaken.weaken hd.weaken.weaken
    (PolyEnum.fin hg.weaken.weaken) hG.weaken.weaken (hγ.weaken.weaken.app a) (hγ.weaken.weaken.app b)
  have det := periodBirdDetCoeff_poly hn.weaken.weaken hg.weaken.weaken hT.weaken.weaken pulled
  exact RankOne.periodPowCoeff_poly en.weaken.weaken hm.weaken.weaken hT.weaken.weaken det

/-- The uniform computation for the written rectangular metric. -/
noncomputable def writtenRectangularMetricUniform {n δ g m r : ℕ}
    (T : Fin n → Fin n → Fin n → ℚ) (G : Matrix (Fin δ) (Fin δ) (Fin n → ℚ))
    (hg : g ≤ δ) (e : Fin r ≃ SST (m • ω δ g)) :
    Matrix (Fin r) (Fin r) (Fin n → ℚ) :=
  periodRectangularMetricUniform T G
    (fun a => (Weyl.gam (m • ω δ g) ℚ (e a)).submatrix id (Fin.castLE hg))
    (((Weyl.flagY (m • ω δ g))⁻¹).submatrix e e) m

set_option maxHeartbeats 1200000 in
theorem writtenRectangularMetricUniform_poly {Γ : Ctx} {n δ m g : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {G : ∀ i, Matrix (Fin (δ i)) (Fin (δ i)) (Fin (n i) → ℚ)}
    (hg : ∀ i, g i ≤ δ i) (hn : PolyU Γ n) (hδ : PolyU Γ δ) (hg' : Poly Γ g)
    (hm : PolyU Γ m) (roomBound : PBd Γ fun i => room (δ i) (m i))
    (hT : Poly Γ T) (hG : Poly Γ G) :
    Poly Γ fun i => writtenRectangularMetricUniform (T i) (G i) (hg i)
      (Enumeration.equiv (SST (m i • ω (δ i) (g i)))) := by
  have gu : PolyU Γ g := PolyU.of_le hg' hδ hg
  let frame := (Flags.power hδ hg' hm.toPoly roomBound fun _ => le_rfl).flagged
  let er := PolyEnum.fin frame.enum.enumCard
  let ed := PolyEnum.fin hδ
  let eg := PolyEnum.fin gu
  let label (i : Γ.ι) := ⇑(Enumeration.equiv (SST (m i • ω (δ i) (g i))))
  have enumerated := periodEnumerationIndex_poly frame.enum
  have hinv := Poly.submatrix (e := label) (e' := label) er er frame.inv.poly enumerated enumerated
  let Δ := Γ.all fun i => Fin (Enumeration.card (SST (m i • ω (δ i) (g i))))
  have hflag : Poly Δ fun q => gam (m q.1 • ω (δ q.1) (g q.1)) ℚ (label q.1 q.2.1) :=
    frame.γ.weaken.app enumerated
  have hcast : Poly (Δ.all fun p => Fin (g p.1)) fun p => p.2.1.castLE (hg p.1.1) :=
    Poly.var.fin_castLE
  have flags := Poly.submatrix (Γ := Δ) (e := fun _ => id)
    (e' := fun q => Fin.castLE (hg q.1)) ed.weaken eg.weaken hflag Poly.var hcast
  exact periodRectangularMetricUniform_poly hn ed er gu hm hT hG (Poly.lam er flags) hinv

variable {p n r δ g m : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ F} {A : Fin n → Finset (ZMod p)}

/-- The uniform algorithm has exactly the same output in period
coordinates as the previous fixed-size determinant computation. -/
theorem writtenRectangularMetricUniform_eq (hz : IsPrimitiveRoot ζ p)
    (pres : IsPeriodPresentation ζ F θ A) (size : ∀ i, (A i).card = finrank F K)
    (G : Matrix (Fin δ) (Fin δ) (Fin n → ℚ)) (hg : g ≤ δ) (e : Fin r ≃ SST (m • ω δ g)) :
    let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
    writtenRectangularMetricUniform T G hg e = writtenRectangularMetric T G hg e := by
  let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
  have same (B : Matrix (Fin g) (Fin g) (Fin n → ℚ)) :
      periodBirdDetCoeff T B = RankOne.periodDetCoeff T g B := by
    apply θ.equivFun.symm.injective
    exact (decode_periodBirdDetCoeff hz pres size B).trans (RankOne.decode_periodDetCoeff hz pres size g B).symm
  change writtenRectangularMetricUniform T G hg e = writtenRectangularMetric T G hg e
  unfold writtenRectangularMetricUniform writtenRectangularMetric periodRectangularMetricUniform periodRectangularMetric
  apply congrArg (fun M : Matrix (Fin r) (Fin r) (Fin n → ℚ) =>
    periodRationalPullback M (((Weyl.flagY (m • ω δ g))⁻¹).submatrix e e)
      (((Weyl.flagY (m • ω δ g))⁻¹).submatrix e e))
  apply Matrix.ext
  intro a b
  rw [same]

end PrimeFiltration.OneField
