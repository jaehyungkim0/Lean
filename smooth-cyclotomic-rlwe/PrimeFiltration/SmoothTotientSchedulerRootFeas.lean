import PrimeFiltration.SmoothTotientSquareCost
import PrimeFiltration.SmoothTotientSchedulerRoot
import PrimeFiltration.PeriodImprovementTrialCost
import QL.Run.Short.Subst

namespace PrimeFiltration

open QL QL.P01 QL.Shape QL.Approx Matrix Module NumberField OneField

set_option maxHeartbeats 2600000 in
theorem smoothSchedulerRoot_retry_feas
    {Γ : Ctx} {p n δ : Γ.ι → ℕ} {ν : ∀ i, Shape (δ i)}
    (cs power : ℕ) {F : Γ.ι → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)]
    {θ : ∀ i, Basis (Fin (n i)) ℚ (F i)}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ} {one : ∀ i, Fin (n i) → ℚ}
    (hTable : ∀ i, IsMultiplicationTable (θ i) (T i))
    (unit : ∀ i, (θ i).equivFun.symm (one i) = 1)
    (U : ∀ i, LatData (F i) (Fin (δ i)))
    {x : ∀ i, WrittenLattice (n i) (δ i)}
    {children : ∀ i (a : Path (ν i) (ν i)), WrittenNormalizedMajorant (n i) (writtenShapeRank a.shape)}
    (spos : ∀ i a, 0 < (children i a).2.2)
    (hp : Poly Γ p) (hp₀ : ∀ i, 0 < p i) (hn : PolyU Γ n) (hδ : PolyU Γ δ) (hν : Poly Γ ν)
    (hRoom : PBd Γ fun i => room (δ i) (2*(ν i).cols))
    (hT : Poly Γ T) (ho : Poly Γ one) (hx : Poly Γ x) (hc : Poly Γ children) :
    Feas Γ (fun i => (baseAns cs).add (writtenPlaneAnswers (n i) power)) fun i =>
      (Alg.retry (smoothSchedulerRoot (p i) (T i) (one i) (x i) (ν i) (children i))).inl := by
  let fam := Maps.Family.path hν hRoom
  let Δ := Γ.all fun i => Path (ν i) (ν i)
  have hC : Poly Δ fun j => children j.1 j.2.1 := hc.weaken.app Poly.var
  have hG : Poly Γ fun i a => ((children i a).1, (children i a).2.1) :=
    Poly.lam fam.base.path (hC.fst.mk hC.snd.fst)
  have hS : Poly Γ fun i a => (children i a).2.2 :=
    Poly.lam fam.base.path hC.snd.snd
  have call := smoothSquare_feas cs hTable unit U spos hp hp₀ hn hδ hν hRoom hT ho hx hG hS
  unfold smoothSchedulerRoot
  exact Feas.inl (ans := fun i => (baseAns cs).add (writtenPlaneAnswers (n i) power)) call.retry

end PrimeFiltration
