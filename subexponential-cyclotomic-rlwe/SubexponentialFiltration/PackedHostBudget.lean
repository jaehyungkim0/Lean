import SubexponentialFiltration.PackedInstance
import SubexponentialFiltration.SchedulerRoom
import QL.Close.Format.Printed

namespace SubexponentialFiltration

open QL QL.P01 QL.Common PrimeFiltration OneField

abbrev CappedInstance (k : ℕ) := {i : SmoothTotientInstance // i.rank ≤ k}

noncomputable def packedClassicalAllowance {k : ℕ} (i : CappedInstance k) : ℕ :=
  2^(weakInstanceBlock i.1.origin+1) +
    weakTowerEventBound i.1.origin (weakInstanceDepth i.1.origin)

noncomputable abbrev packedClassicalCtx (k : ℕ) : Ctx :=
  untoldCtx (packedClassicalAllowance (k := k)) (fun i => i.1.input)

theorem packedClassical_budget {Γ : Ctx} {x : Γ.ι → SmoothTotientInstance} {k : ℕ}
    (data : Poly Γ fun i => (x i).input) (rank : ∀ i, (x i).rank ≤ k) :
    PBd Γ fun i => smoothFiltrationRoom (fullInstanceParameters (x i)) := by
  obtain ⟨C,d,room⟩ := schedulerRoom_polynomial fullPlaneExponent (k+k)
  have conductor := (SmoothTotientInstance.setup_poly data).1
  refine ((PBd.const C).mul (conductor.bd.pow d)).of_le fun i => ?_
  exact room (x i).origin.large.le (x i).degree_le (Nat.add_le_add (rank i) (rank i))
    (fullInstanceParameters (x i))

theorem packedClassical_feas (k cs : ℕ) :
    Feas (packedClassicalCtx k) (fun _ => baseAns cs) (fun i => packedInstanceRun i.1) := by
  let Γ := packedClassicalCtx k
  have data : Poly Γ fun i => i.1.input := poly_untold
  have allowance : PBd Γ packedClassicalAllowance := pbd_untold
  exact packedInstanceRun_feas cs data (packedClassical_budget data (·.2))
    (allowance.of_le fun _ => Nat.le_add_right ..)
    (allowance.of_le fun _ => Nat.le_add_left ..)

theorem packedClassical_widths (k cs : ℕ) :
    ∃ z, PBd (packedClassicalCtx k) z ∧ ∀ i,
      (packedInstanceRun i.1).Asks (baseAns cs) (fun q => (InterfaceCode.q q).size ≤ z i) ∧
      (packedInstanceRun i.1).Sure (baseAns cs) (fun out => i.1.valid out ∧ leafCount out ≤ z i) := by
  have h := packedClassical_feas k cs
  obtain ⟨q,hq,asks⟩ := h.asks
  obtain ⟨r,hr,rows⟩ := h.small
  exact ⟨fun i => max (q i) (r i), hq.max hr, fun i => ⟨
    fun a seen => (asks i a seen).trans (le_max_left ..),
    fun out seen => ⟨packedInstanceRun_sure i.1 out (seen.mono fun _ _ _ => trivial),
      (rows i out seen).trans (le_max_right ..)⟩⟩⟩

end SubexponentialFiltration
