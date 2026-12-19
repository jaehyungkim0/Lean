import SubexponentialFiltration.PackedHostBudget
import SubexponentialFiltration.PackedInstanceBounds
import SubexponentialFiltration.PackedInstanceWidth
import SubexponentialFiltration.SamplesFromFeas

namespace SubexponentialFiltration

open QL QL.P01 QL.Common QL.Approx QL.Boot PrimeFiltration OneField
open scoped ENNReal

noncomputable abbrev packedWrittenCtx (k : ℕ) : Ctx :=
  untoldCtx (fun _ : CappedInstance k => 0) (fun i => i.1.input)

noncomputable def packedInstanceDimension (i : SmoothTotientInstance) : ℕ :=
  max (packedSamplingDimension i.origin)
    (periodSchedulerSamplingRank i.degree (i.rank+i.rank) (setting (fullInstanceParameters i)).D)

noncomputable def packedInstanceEvents (i : SmoothTotientInstance) : ℕ :=
  2*(scheduledPlaneEvents i.origin.conductor.totient i.degree i.origin.conductor
    (chooseBlock i.origin.conductor.totient)+1)

set_option maxHeartbeats 3800000 in
theorem packedTrustedSamples (k cs : ℕ) :
    ∃ z E, PBd (packedWrittenCtx k) z ∧ PBd (packedWrittenCtx k) E ∧
      ∃ᵈ (F : Tape.Source) (d : ℕ), ∀ (i : CappedInstance k),
        let U := packedClassicalAllowance i + z i ^ (2*cs)
        let N := E i * packedInstanceEvents i.1
        Part3.Samples F.oracle cs i.1.input (packedInstanceRun i.1) ⊤ (packedInstanceDimension i.1) (2*z i)
          ((N+1)*(bitSize i.1.input + U + (2*z i)^cs + 2)^d : ℕ) := by
  let Γ := packedWrittenCtx k
  have data : Poly Γ fun i => i.1.input := poly_untold
  have room := packedClassical_budget data (·.2)
  obtain ⟨z,hz,width⟩ := packedInstanceRun_width (2*cs) data room
  obtain ⟨E,hE,events⟩ := packedInstanceRun_events (2*cs) data room
  have queries := packedInstanceRun_onInstance (2*cs) data room
  let U (i : CappedInstance k) := packedClassicalAllowance i + z i ^ (2*cs)
  let Δ := untoldCtx (fun p : CappedInstance k × ℕ => U p.1 + p.2) fun p => p.1.1.input
  have changeCtx : Δ.Le (packedClassicalCtx k) Prod.fst := .of_sz .inp
    ((pbd_untold (x := fun p : CappedInstance k × ℕ => p.1.1.input)).add poly_untold.un_leafCount.bd
      |>.of_le fun p => by
        change packedClassicalAllowance p.1 + leafCount p.1.1.input ≤ U p.1 + p.2 + leafCount p.1.1.input
        dsimp only [U]
        omega)
  refine ⟨z,E,hz,hE,?_⟩
  exact samplesFromFeas cs (fun i => Nat.le_add_left (z i ^ (2*cs)) (packedClassicalAllowance i))
    ((packedClassical_feas k (2*cs)).le changeCtx)
    (fun i q asked => onInstanceOf_of_size q (queries i q asked) (width i q asked)) events

end SubexponentialFiltration
