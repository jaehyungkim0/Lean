import PrimeFiltration.RankOneProgram
import QL.Algo.Lattice.Rat.Reduce
import QL.Poly.Tactic.Enc.Derive

namespace PrimeFiltration.RankOne
open QL QL.P01 OneField Matrix Finset

/-- A fixed vector of length two can be built from its two entries. -/
theorem polyPair {Γ : Ctx} {α : Type} [Enc α] {a : Γ.ι → Fin 2 → α}
    (ha : Poly Γ (fun i => a i 0)) (hb : Poly Γ (fun i => a i 1)) : Poly Γ a := by
  refine (ha.vecCons (hb.vecCons (Poly.vecEmpty (α := fun _ => α)))).congr ?_
  intro i; funext j; fin_cases j <;> rfl

private theorem polyMat {Γ : Ctx} {M : Γ.ι → MatQ}
    (hm : ∀ j k, Poly Γ fun i => M i j k) : Poly Γ M :=
  polyPair (polyPair (hm 0 0) (hm 0 1)) (polyPair (hm 1 0) (hm 1 1))

theorem polyPeriod {Γ : Ctx} {p : Γ.ι → ℕ} {a : Γ.ι → PairQ}
    (hp : Poly Γ p) (ha : Poly Γ a) : Poly Γ fun i => periodMulMatrix (p i) (a i) := by
  apply polyMat; intro j k
  fin_cases j <;> fin_cases k <;> simp only [periodMulMatrix, Matrix.of_apply] <;> poly

theorem polyMul {Γ : Ctx} {p : Γ.ι → ℕ} {a b : Γ.ι → PairQ}
    (hp : Poly Γ p) (ha : Poly Γ a) (hb : Poly Γ b) : Poly Γ fun i => mulCoeff (p i) (a i) (b i) := by
  have M := polyPeriod hp ha
  apply polyPair <;> simp only [mulCoeff, mulVec, dotProduct, Fin.sum_univ_two] <;> poly

private theorem polyInv {Γ : Ctx} {G : Γ.ι → MatQ} (hG : Poly Γ G) : Poly Γ fun i => inv2 (G i) := by
  apply polyMat; intro j k; fin_cases j <;> fin_cases k <;> simp only [inv2, Matrix.of_apply] <;> poly

private theorem polyGram {Γ : Ctx} {p : Γ.ι → ℕ} {h : Γ.ι → PairQ} {C : Γ.ι → MatQ}
    (hp : Poly Γ p) (hh : Poly Γ h) (hC : Poly Γ C) : Poly Γ fun i => gram (p i) (h i) (C i) := by
  apply polyMat; intro j k
  have M := polyPeriod hp (polyMul hp (polyMul hp hh (show Poly Γ (fun i => C i j) by poly))
    (show Poly Γ (fun i => C i k) by poly))
  simp only [gram, trCoord, Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply]
  poly

private theorem polyFinish {Γ : Ctx} {p : Γ.ι → ℕ} {h : Γ.ι → PairQ} {C : Γ.ι → MatQ}
    {z : Γ.ι → Fin 2 → ℤ} (hp : Poly Γ p) (hh : Poly Γ h) (hC : Poly Γ C) (hz : Poly Γ z) :
    Poly Γ fun i => finish (p i) (h i) (C i) (z i) := by
  have inv := polyInv (polyGram hp hh hC)
  have u : Poly Γ fun i => weights (gram (p i) (h i) (C i)) (z i) := by
    apply polyPair <;> simp only [weights, mulVec, dotProduct, Fin.sum_univ_two, rats] <;> poly
  have y : Poly Γ fun i => coords (C i) (weights (gram (p i) (h i) (C i)) (z i)) := by
    apply polyPair <;> simp only [coords, Fin.sum_univ_two] <;> poly
  have f := polyMul hp hh y
  have w : Poly Γ fun i => functional (p i) (h i) (C i) (z i) := by
    apply polyPair <;> simp only [functional, Pi.smul_apply, smul_eq_mul] <;> poly
  have v : Poly Γ fun i => (p i:ℚ)^2 * (rats (z i) ⬝ᵥ weights (gram (p i) (h i) (C i)) (z i)) := by
    simp only [rats, dotProduct, Fin.sum_univ_two, pow_two]; poly
  exact (polyMul hp w w).mk v

/-- Uniform polynomial bit time and polynomial output size, in the pinned
model, from the given input alone. Only positive definiteness is a promise. -/
theorem initialize_poly {Γ : Ctx} {p : Γ.ι → ℕ} {x : Γ.ι → WrittenLattice 2 1}
    (hp : Poly Γ p) (hx : Poly Γ x)
    (pos : ∀ i, (gram (p i) ((x i).2 0 0) (idealRows (x i))).PosDef) :
    Poly Γ fun i => initializeLine (p i) (x i) := by
  have rows : Poly Γ fun i => idealRows (x i) := by apply polyMat; intro j k; unfold idealRows; poly
  have h : Poly Γ fun i => (x i).2 0 0 := by poly
  have G := polyGram hp h rows
  have inv := polyInv G
  have basis := Poly.lllRat inv (fun i => inv2_eq _ ▸ (pos i).inv)
  apply polyFinish hp h rows
  unfold first; poly

end PrimeFiltration.RankOne
