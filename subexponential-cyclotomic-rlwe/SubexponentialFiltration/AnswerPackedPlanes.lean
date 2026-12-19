import SubexponentialFiltration.PackedScheduledPlane
import QL.Run.Short.Subst

namespace SubexponentialFiltration

open QL QL.P01 PrimeFiltration OneField

noncomputable abbrev packedPlaneAnswers (o : SmoothTowerOrigin) :=
  certifiedPlaneAnswers (o.rationalBasis (weakTowerStage o)) (o.multiplication (weakTowerStage o))
    (weakInstanceQuality o (weakInstanceDepth o))

theorem answerPackedPlanes_feas {Γ : Ctx} {o : Γ.ι → SmoothTowerOrigin} {α : Γ.ι → Type} [∀ i, Enc (α i)]
    {t : ∀ i, Alg (PlaneBodySig (weakTowerDegree (o i))) (α i)} (cs : ℕ)
    (origin : Poly Γ o)
    (host : Feas Γ (fun i => (baseAns cs).add (packedPlaneAnswers (o i))) t)
    (valid : ∀ i r, (t i).Asked ((baseAns cs).add (packedPlaneAnswers (o i))) (.inr r) →
      ValidGeneralPlane ((o i).rationalBasis (weakTowerStage (o i))) r)
    (block : PBd Γ (fun i => 2^(weakInstanceBlock (o i)+1)))
    (events : PBd Γ (fun i => weakTowerEventBound (o i) (weakInstanceDepth (o i)))) :
    Feas Γ (fun _ => baseAns cs) (fun i => (t i).answer (packedScheduledPlane (o i))) := by
  let Δ := Γ.query (fun i => generalPlaneSig (weakTowerDegree (o i)))
    (fun i r => (t i).Asked ((baseAns cs).add (packedPlaneAnswers (o i))) (.inr r))
  have remote : Poly Δ (fun p => p.2.1) := Poly.query
  refine host.answer (h := fun i => packedScheduledPlane (o i)) ?_
    (fun i r _ => packedScheduledPlane_sure (o i) r (baseAns cs))
  exact (packedScheduledPlane_brisk cs origin.weaken remote (fun p => valid p.1 p.2.1 p.2.2)
    block.weaken events.weaken).anyPace

end SubexponentialFiltration
