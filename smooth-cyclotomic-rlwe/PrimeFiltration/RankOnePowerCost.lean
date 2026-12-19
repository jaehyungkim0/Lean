import PrimeFiltration.RankOnePowers
import PrimeFiltration.RankOneCost
import QL.Data.Matrix.Det

namespace PrimeFiltration.RankOne
open OneField QL QL.P01 Matrix

theorem powCoeff_poly {Γ : Ctx} {p k : Γ.ι → ℕ} {a : Γ.ι → PairQ}
    (hp : Poly Γ p) (ha : Poly Γ a) (hk : PolyU Γ k) :
    Poly Γ fun i => powCoeff (p i) (a i) (k i) := by
  have M := polyPeriod hp ha
  have P := Poly.matrix_pow (Poly.const (1:ℚ)) M hk
  apply polyPair <;> simp only [powCoeff, mulVec, dotProduct, Fin.sum_univ_two] <;> poly

theorem writePower_poly {Γ : Ctx} {p k : Γ.ι → ℕ} {C : Γ.ι → MatQ} {h : Γ.ι → PairQ}
    (hp : Poly Γ p) (hC : Poly Γ C) (hh : Poly Γ h) (hk : PolyU Γ k) :
    Poly Γ fun i => writePower (p i) (C i) (h i) (k i) := by
  have count : PolyEnum Γ fun i => Fin (k i + 1) := by poly
  have gen : Poly Γ fun i => monomial (p i) (C i) (k i) := by
    apply Poly.lam count
    apply polyMul hp.weaken
    · apply powCoeff_poly hp.weaken (by poly)
      exact Poly.var.un_fin_val (hk.un_succ.bd.weaken)
    · apply powCoeff_poly hp.weaken (by poly)
      exact hk.weaken.un_sub_nat Poly.var.fin_val
  have sub := Poly.zspan_range (Poly.const (0:PairQ)) gen
  have rows := sub.rankBasis (n := fun _ => 2) (by poly)
  have out : Poly Γ fun i => powerRows (p i) (C i) (k i) := by unfold powerRows; poly
  have metric := powCoeff_poly hp hh hk
  unfold writePower pack
  apply Poly.mk (by poly)
  exact Poly.lam (by poly) (Poly.lam (by poly) metric.weaken.weaken)

/-- Includes the construction of the power ideal and metric, not only reduction
of an already written power. The exponent is charged by its value. -/
theorem initializePower_poly {Γ : Ctx} {p k : Γ.ι → ℕ} {C : Γ.ι → MatQ} {h : Γ.ι → PairQ}
    (hp : Poly Γ p) (hC : Poly Γ C) (hh : Poly Γ h) (hk : PolyU Γ k)
    (pos : ∀ i, let x := writePower (p i) (C i) (h i) (k i)
      (gram (p i) (x.2 0 0) (idealRows x)).PosDef) :
    Poly Γ fun i => initializePower (p i) (C i) (h i) (k i) :=
  initialize_poly hp (writePower_poly hp hC hh hk) pos

end PrimeFiltration.RankOne
