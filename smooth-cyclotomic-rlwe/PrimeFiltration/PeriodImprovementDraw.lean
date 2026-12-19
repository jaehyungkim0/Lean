import PrimeFiltration.PeriodImprovementQuery
import PrimeFiltration.PeriodImprovementReduction

namespace PrimeFiltration.OneField

open QL QL.P01 QL.Shape QL.Square Matrix

variable {n r u δ g j D : ℕ}

abbrev WrittenImprovementSample (n r : ℕ) :=
  (Fin r → Fin n → ℚ) × (Fin r → Fin n → ℚ) × (Fin n → ℚ)

/-- Reconstruct the lattice sample, perform the integral shear reduction,
and accept it when the projected vector passes the exact norm test. -/
noncomputable def writtenImprovementDrawOutput (p : ℕ) (R : ℚ)
    (T : Fin n → Fin n → Fin n → ℚ) (Z : Fin D → Fin r → Fin n → ℚ)
    (L : Fin u → Fin u → Fin r → ℚ) (cap : WrittenCovariance (n := n) (r := u))
    (χ axis : Fin r → Fin n → ℚ) (y : Fin D → ℤ) : Option (WrittenImprovementSample n r) := by
  classical
  exact
    let x := periodLatticeAnswer T Z y
    let reduced := writtenImprovementReduction p R T χ axis x
    if periodRoundingAccept T L cap 0 reduced.2.1 then some reduced else none

/-- The bounded initial draw of one improvement trial. -/
noncomputable def writtenImprovementDraw [Part3.Apps] [Pow2Rule]
    (p Θ : ℕ) (cells : List (List ℕ)) (x : WrittenLattice n δ)
    (e : Fin r ≃ SST ((2*j) • ω δ g)) (f : Fin u ≃ SST (j • ω δ g))
    (s : ℚ) (q G : WrittenCovariance (n := n) (r := r)) (χ : Fin r → Fin n → ℚ) :
    Alg SamplingAndCoins (Option (WrittenImprovementSample n r)) :=
  let T := periodMultiplicationTable p (readPeriodCells n cells)
  let Z := writtenSharpLatticeBasis (writtenSharpLatticeRows T (Matrix.of (periodSharpRows p n cells))
    (writtenWeylLattice T x ((2*j) • ω δ g) e))
  let U := (writtenImprovementShear p T q G χ).2.2
  let H := writtenWeylMetric T x.2 (j • ω δ g) f
  let cap := ((Θ : ℚ) * periodQuadricRoot Θ s) • H
  (sample (writtenImprovementQuery p cells x e q G χ)).bind fun y =>
    Alg.step [] (writtenImprovementDrawOutput p (Θ^11 : ℕ) T Z (rationalTableauFlagLift e f) cap χ U y)

theorem writtenImprovementDrawOutput_poly {Γ : Ctx} {p n r u D : Γ.ι → ℕ}
    {R : Γ.ι → ℚ} {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {Z : ∀ i, Fin (D i) → Fin (r i) → Fin (n i) → ℚ}
    {L : ∀ i, Fin (u i) → Fin (u i) → Fin (r i) → ℚ}
    {cap : ∀ i, WrittenCovariance (n := n i) (r := u i)}
    {χ axis : ∀ i, Fin (r i) → Fin (n i) → ℚ} {y : ∀ i, Fin (D i) → ℤ}
    (hp : Poly Γ p) (hn : PolyU Γ n) (hr : PolyU Γ r) (hu : PolyU Γ u) (hD : PolyU Γ D)
    (hR : Poly Γ R) (hT : Poly Γ T) (hZ : Poly Γ Z) (hL : Poly Γ L) (hcap : Poly Γ cap)
    (hχ : Poly Γ χ) (haxis : Poly Γ axis) (hy : Poly Γ y) :
    Poly Γ fun i => writtenImprovementDrawOutput (p i) (R i) (T i) (Z i) (L i) (cap i) (χ i) (axis i) (y i) := by
  classical
  have answer := periodLatticeAnswer_poly hn hr hD hT hZ hy
  have red := writtenImprovementReduction_poly hp hn hr hR hT hχ haxis answer
  have zero : Poly Γ fun i => (0 : Fin (r i) → Fin (n i) → ℚ) :=
    Poly.lam (PolyEnum.fin hr) (Poly.lam (PolyEnum.fin hn).weaken (Poly.const 0))
  exact Poly.ite' (periodRoundingAccept_poly hn hr hu hT hL hcap zero red.snd.fst) red.some Poly.none

end PrimeFiltration.OneField
