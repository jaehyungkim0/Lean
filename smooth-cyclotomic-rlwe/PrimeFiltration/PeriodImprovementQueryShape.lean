import PrimeFiltration.PeriodImprovementTrial
import PrimeFiltration.PeriodImprovementDrawSpec

namespace PrimeFiltration.OneField

open QL QL.P01 QL.Shape QL.Square Matrix

/-- The written plane query has the published scale and threshold, with
a bounded coefficient on the conductor-normalized mesh. -/
structure WrittenImprovementPlaneInput {n : ℕ} (p Θ : ℕ) (q : WrittenShearQuery n) : Prop where
  shear : q.1 = ((Θ^11 : ℕ) : ℚ)
  cutoff : q.2.2 = ((Θ^4 : ℕ) : ℚ)
  coord : ∀ a, |q.2.1 a| ≤ 1 ∧ ∃ z : ℤ, q.2.1 a = z*periodShearMesh p q.1

theorem periodShearReduced_round {n p : ℕ} (hp : 0 < p) {r : ℚ} (hr : 1 ≤ r)
    (t : Fin n → ℚ) (a : Fin n) :
    let u : Fin n → ℚ := fun i => t i-(periodShearInteger t i : ℚ)
    let z := periodShearRound p r u a
    |z| ≤ 1 ∧ ∃ k : ℤ, z = k*periodShearMesh p r := by
  intro u z
  have pOne : (1 : ℚ) ≤ p := by exact_mod_cast Nat.succ_le_iff.2 hp
  have pPos : (0 : ℚ) < p := Nat.cast_pos.2 hp
  have rPos : 0 < r := zero_lt_one.trans_le hr
  have mesh : periodShearMesh p r ≤ 1 := by
    unfold periodShearMesh
    apply (div_le_one (by positivity)).2
    have h : (16 : ℚ) ≤ 16*(p : ℚ)*r := by nlinarith
    linarith
  have tz : |u a| ≤ 1/2 := abs_le.2
    ⟨(periodShearReduced_mem t a).1.le,(periodShearReduced_mem t a).2⟩
  have err := periodShearRound_dist hp rPos u a
  refine ⟨?_, ⟨(round (u a/periodShearMesh p r) : ℤ),mul_comm ..⟩⟩
  have eq : z = (z-u a)+u a := by ring
  rw [eq]
  exact (abs_add_le _ _).trans (by linarith only [err,tz,mesh])

theorem writtenImprovementDraw_plane_input {n r u δ g j : ℕ} [Part3.Apps] [Pow2Rule]
    (p Θ : ℕ) (hp : 0 < p) (hΘ : 0 < Θ) (cells : List (List ℕ)) (x : WrittenLattice n δ)
    (e : Fin r ≃ SST ((2*j) • ω δ g)) (f : Fin u ≃ SST (j • ω δ g))
    (s : ℚ) (q G : WrittenCovariance (n := n) (r := r)) (χ : Fin r → Fin n → ℚ)
    (ans : AllowedAnswers SamplingAndCoins) {S : WrittenImprovementSample n r}
    (out : (writtenImprovementDraw p Θ cells x e f s q G χ).Out ans (some S)) :
    WrittenImprovementPlaneInput p Θ (writtenImprovementPlaneQuery Θ S.2.2) := by
  classical
  unfold writtenImprovementDraw at out
  obtain ⟨y,_,last⟩ := Alg.out_bind.1 out
  let T := periodMultiplicationTable p (readPeriodCells n cells)
  let Z := writtenSharpLatticeBasis (writtenSharpLatticeRows T (Matrix.of (periodSharpRows p n cells))
    (writtenWeylLattice T x ((2*j) • ω δ g) e))
  let z := periodLatticeAnswer T Z y
  let v := (writtenImprovementShear p T q G χ).2.2
  let ρ := (Θ : ℚ)*periodQuadricRoot Θ s
  let H := writtenWeylMetric T x.2 (j • ω δ g) f
  have returned := (Alg.out_step.1 last).symm
  change writtenImprovementDrawOutput p ((Θ^11 : ℕ) : ℚ) T Z (rationalTableauFlagLift e f) (ρ • H) χ v y =
    some S at returned
  dsimp only [writtenImprovementDrawOutput] at returned
  split at returned
  · have same := Option.some.inj returned
    subst S
    refine ⟨rfl,rfl,?_⟩
    intro a
    have R : (1 : ℚ) ≤ ((Θ^11 : ℕ) : ℚ) := by exact_mod_cast Nat.succ_le_iff.2 (pow_pos hΘ 11)
    exact periodShearReduced_round hp R (periodDotProduct T z v) a
  · contradiction

end PrimeFiltration.OneField
