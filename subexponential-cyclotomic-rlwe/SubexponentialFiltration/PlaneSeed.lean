import SubexponentialFiltration.PlaneSplit
import SubexponentialFiltration.SplitProductRound
import SubexponentialFiltration.BlockCorrection
import SubexponentialFiltration.WeakPlaneStage
import PrimeFiltration.SmoothTotientTowerLine

namespace SubexponentialFiltration

open QL QL.P01 PrimeFiltration OneField Matrix

/-- The direct sum used to present a product of the selected block
ideals and their orthogonal metric coefficients. -/
def scalarProductInput {n : ℕ} (x : WrittenLattice n 2)
    (i j : Fin 2) (g h : Fin n → ℚ) : WrittenLattice n 2 :=
  (fun a => if a = 0 then x.1 i else x.1 j, !![g,0;0,h])

/-- Exact block rounding with triangular correction of the centers.
All returned coefficients remain in the integral split coordinates. -/
noncomputable def seedSplitRound {n : ℕ} (m tries : ℕ)
    (T : Fin (n+1) → Fin (n+1) → Fin (n+1) → ℚ) (one : Fin (n+1) → ℚ)
    (x : WrittenLattice (n+1) 2) (scale : ℚ) :
    Alg SamplingAndCoins (Option (WrittenPlaneForm (n+1))) :=
  let g := x.2 0 0
  let cross := x.2 0 1
  let t := periodProduct T cross (tableScalarInverse T g)
  let h := x.2 1 1 - periodProduct T cross t
  let H := scale • x.2
  (splitProductRound m tries T one (scalarProductInput x 0 0 g g) (H 0 0)).andThen fun a =>
    let cb := writtenSplitCross T t (H 0 0) (H 0 1) a
    (splitProductRound m tries T one (scalarProductInput x 0 1 g h) cb).andThen fun b =>
      let cc := writtenSplitLast T t (H 0 0) (H 0 1) (H 1 1) a b
      (splitProductRound m tries T one (scalarProductInput x 1 1 h h) cc).andThen fun c =>
        Alg.step [] (some !![a,b;b,c])

/-- Leaf of the weak-plane recursion. The block reduction and integral
recode are classical, and the three scalar roundings use the short
dual. The result is checked in the caller's basis. -/
noncomputable def classicalPlaneSeed {n : ℕ} (m k tries : ℕ)
    (T : Fin (n+1) → Fin (n+1) → Fin (n+1) → ℚ) (one : Fin (n+1) → ℚ)
    (A : ℚ) (req : GeneralPlaneRequest (n+1)) :
    Alg SamplingAndCoins (Option (WrittenPlaneForm (n+1))) :=
  let x := req.1
  let X := req.2
  let v := classicalPlaneVector k T (periodParentRows x) x.2
  let R := planeSplit T one x v
  (seedSplitRound m tries T one R.2 (A*X/2)).andThen fun out =>
    guardGeneralForm T x A X (some (tableFormUnpull T R.1 out))

theorem classicalPlaneSeed_sound {n : ℕ} (m k tries : ℕ)
    (T : Fin (n+1) → Fin (n+1) → Fin (n+1) → ℚ) (one : Fin (n+1) → ℚ)
    (A : ℚ) (req : GeneralPlaneRequest (n+1)) (answers : AllowedAnswers SamplingAndCoins) :
    (classicalPlaneSeed m k tries T one A req).Sure answers
      (fun out => ∀ h ∈ out, generalFormAccept T req.1 A req.2 h) := by
  intro out trace h mem
  have eq : out = some h := mem
  subst out
  unfold classicalPlaneSeed at trace
  obtain ⟨_,_,verified⟩ := Alg.out_andThen.mp trace
  exact ((guardGeneralForm_sound T req.1 A req.2 _ answers) _ verified h rfl).2

end SubexponentialFiltration
