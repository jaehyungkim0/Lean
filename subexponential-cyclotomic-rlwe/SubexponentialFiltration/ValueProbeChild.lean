import SubexponentialFiltration.ValueProbeCost
import SubexponentialFiltration.WeakTowerProgram

namespace SubexponentialFiltration

open QL QL.P01 PrimeFiltration OneField Matrix Module NumberField

theorem valueProbeBody_child {n N m J A j₀ : ℕ} [NeZero m]
    (hA : 0 < A) (D₀ : Matrix (Fin N) (Fin (n+1)) ℚ)
    (T : Fin (n+1) → Fin (n+1) → Fin (n+1) → ℚ) (one : Fin (n+1) → ℚ)
    (q : GeneralPlaneRequest (n+1)) (ans : AllowedAnswers (PlaneBodySig (n+1))) :
    (valueProbeBody m J A j₀ D₀ T one q.1 q.2).Asks ans
      (Sum.elim (fun _ => True) (WeakPlaneChild m J A T one q)) := by
  let ok := Sum.elim (fun _ : SamplingAndCoins.Query => True) (WeakPlaneChild m J A T one q)
  let start := (Alg.ask (S := PlaneBodySig (n+1)) (.inr q)).bind
    (guardGeneralForm T q.1 A q.2)
  have init : start.Asks ans ok :=
    (Alg.Asks.ask (show ok (.inr q) from .inl rfl)).bind (fun _ _ => .step)
  unfold valueProbeBody
  apply Alg.Asks.andThen init.tries
  intro H _
  let seed := writtenPlaneSeed q.1 H (2*A*q.2)
  have body := valueAscent_shearAsks (m := m) (J := J) (j₀ := j₀) hA D₀ T one q.1 q.2 seed ⊤
  unfold readValueTensor
  refine Alg.Asks.subst (fun _ _ _ => trivial) (body.bind (fun _ _ => .step)) ?_
  intro call hc
  cases call with
  | inl l => exact Alg.Asks.ask trivial
  | inr w =>
    exact (Alg.Asks.ask (show ok (.inr (tableWrittenFreePlane T one w,w.2.2)) from
      .inr ⟨w,hc,rfl⟩)).bind (fun _ _ => .step)

end SubexponentialFiltration
