import PrimeFiltration.PeriodSquareCost
import PrimeFiltration.PeriodSchedulerRoot
import PrimeFiltration.PeriodImprovementTrialCost
import QL.Run.Short.Subst

namespace PrimeFiltration.OneField

open QL QL.P01 QL.Shape QL.Approx Matrix Module NumberField

set_option maxHeartbeats 2600000 in
theorem periodSchedulerRoot_retry_feas
    {Γ : Ctx} {p n δ : Γ.ι → ℕ} {ν : ∀ i, Shape (δ i)}
    (cs power : ℕ) {K : Γ.ι → Type} [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    [∀ i, Fact (p i).Prime] [∀ i, IsCyclotomicExtension {p i} ℚ (K i)]
    {ζ : ∀ i, K i} {F : ∀ i, IntermediateField ℚ (K i)}
    {θ : ∀ i, Basis (Fin (n i)) ℚ (F i)} {A : ∀ i, Fin (n i) → Finset (ZMod (p i))}
    (hz : ∀ i, IsPrimitiveRoot (ζ i) (p i)) (pres : ∀ i, IsPeriodPresentation (ζ i) (F i) (θ i) (A i))
    (size : ∀ i t, (A i t).card = finrank (F i) (K i))
    (U : ∀ i, LatData (F i) (Fin (δ i)))
    {x : ∀ i, WrittenLattice (n i) (δ i)}
    {children : ∀ i (a : Path (ν i) (ν i)), WrittenNormalizedMajorant (n i) (writtenShapeRank a.shape)}
    (spos : ∀ i a, 0 < (children i a).2.2)
    (hp : Poly Γ p) (hn : PolyU Γ n) (hδ : PolyU Γ δ) (hν : Poly Γ ν)
    (hRoom : PBd Γ fun i => room (δ i) (2*(ν i).cols))
    (hCells : Poly Γ fun i => writeCells (A i)) (hx : Poly Γ x) (hc : Poly Γ children) :
    Feas Γ (fun i => (baseAns cs).add (writtenPlaneAnswers (n i) power)) fun i =>
      (Alg.retry (periodSchedulerRoot (p i) (writeCells (A i)) (x i) (ν i) (children i))).inl := by
  let fam := Maps.Family.path hν hRoom
  let Δ := Γ.all fun i => Path (ν i) (ν i)
  have hC : Poly Δ fun j => children j.1 j.2.1 := hc.weaken.app Poly.var
  have hG : Poly Γ fun i a => ((children i a).1, (children i a).2.1) :=
    Poly.lam fam.base.path (hC.fst.mk hC.snd.fst)
  have hS : Poly Γ fun i a => (children i a).2.2 :=
    Poly.lam fam.base.path hC.snd.snd
  have call := writtenSquare_feas K cs hz pres size U spos hp hn hδ hν hRoom hCells hx hG hS
  unfold periodSchedulerRoot
  exact Feas.inl (ans := fun i => (baseAns cs).add (writtenPlaneAnswers (n i) power)) call.retry

end PrimeFiltration.OneField
