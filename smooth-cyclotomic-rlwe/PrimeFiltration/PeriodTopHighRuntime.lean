import PrimeFiltration.PeriodTopTowerAnswer
import PrimeFiltration.PeriodSmoothBits

namespace PrimeFiltration.OneField

open QL QL.P01 Real
open scoped ENNReal

abbrev periodTopSmoothBound (x : PeriodTopHighInput) : ℕ :=
  periodTowerPrimeBound x.1.input.conductor

def periodTopTowerExponent (C a : ℕ) (x : PeriodTopHighInput) : ℕ :=
  periodTowerCapExponent C a x.1.input.conductor (periodTopSmoothBound x)

def periodTopTowerShare (C a : ℕ) (x : PeriodTopHighInput) : ℕ :=
  2^(periodTopTowerExponent C a x)

noncomputable def periodTopClosedRoom (C a : ℕ) (x : PeriodTopHighInput) : ℕ :=
  max (periodTopHighRoom x) (periodTopTowerShare C a x)

noncomputable abbrev periodTopClosedCtx (C a : ℕ) : Ctx :=
  .two PeriodTopHighInput (fun x => enc x.1.input) (periodTopClosedRoom C a) (fun x => leafCount x.1.input)

def periodTopClosedFactor (C a e : ℕ) (x : PeriodTopHighInput) : ℕ :=
  periodTowerTime (periodTopTowerShare C a x) e x.1.stage 1 + 1

set_option maxHeartbeats 3800000 in
theorem periodTopHighRuntime (cs : ℕ) :
    ∃ C a e : ℕ,
      Vegas (periodTopClosedCtx C a) (fun _ => QL.gaussian cs)
        (fun x => x.1.closedHigher x.2)
        (fun x => IsFiltrationOver x.1.toPeriodTopFieldInput.basis x.1.input.lattice x.1.lattice)
        (fun x => ↑(periodTopClosedFactor C a e x)) ∧
      ∀ (x : PeriodTopHighInput),
        (x.1.closedHigher x.2).Asks (baseAns cs)
          (OnInstance (max (x.1.samplingDim x.2) (periodTopTowerShare C a x))) := by
  obtain ⟨C,room⟩ := periodTowerProperRoom_le
  obtain ⟨R,a,e,resource⟩ := periodTowerRunResources_exists cs
  let Γ := periodTopClosedCtx C a
  let p (x : Γ.ι) := x.1.input.conductor
  let b (x : Γ.ι) := periodTopSmoothBound x
  let H (x : Γ.ι) := periodTopTowerShare C a x
  let M (x : Γ.ι) := periodTowerRoomCap C (p x) (b x)
  have ctx : Γ.Le periodTopHighCtx id :=
    Ctx.Le.of_two .inp (PBd.one_of_two.of_le fun _ => le_max_left _ _) PBd.two_of_two
  have hH : PBd Γ H := PBd.one_of_two.of_le fun _ => le_max_right _ _
  have deg : PolyU Γ fun x => x.1.input.degreePred+1 := periodTopHighCtx_degree.le ctx
  have depth := (periodTowerDepth_poly deg (fun x => Nat.succ_pos x.1.input.degreePred)).bd
  have cap x : (M x+2)^a ≤ H x :=
    periodTowerRoomCap_power_le C a (periodTowerPrimeBound_ge_two (p x))
  have covers (x : Γ.ι) k (q : PeriodTowerQuery (k+1)) (eq : q.1.conductor = p x) :
      periodTowerProperRoom q ≤ M x := by
    apply periodTowerRoomCap_ge (C := C) (b := b x) x.1.prime.pos ?_ k q eq
    intro j r same
    have pr : periodTowerPrimeBound r.1.conductor ≤ b x := by rw [same]
    simpa only [same] using room r (b := b x) (periodTowerPrimeBound_ge_two (p x)) pr
  refine ⟨C,a,e,periodTopTowerAnswer_vegas cs (x := id) ((periodTopHigh_vegas cs).le ctx) hH depth cap covers resource,?_⟩
  obtain ⟨power,size⟩ := periodTowerCorrect_uniform
  intro x
  have ans := x.1.openHigher_abides x.2 cs power size
  unfold PeriodTopInstance.closedHigher
  refine Alg.Asks.answer_asked (fun q _ => periodTowerRun_sure cs _ q)
    (fun q h => OnInstance.mono (le_max_left _ _) q (ans.asks (.inl q) h)) fun q h => ?_
  have pq := (ans.asks (.inr q) h).1
  have res := resource (cap x) (covers x) x.1.stage q pq (1+leafCount q.1) le_rfl
  exact res.2.2.mono fun r hr => OnInstance.mono (le_max_right _ _) r hr.1

end PrimeFiltration.OneField
