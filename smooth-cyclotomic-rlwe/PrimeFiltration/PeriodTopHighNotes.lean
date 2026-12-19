import PrimeFiltration.PeriodTopHighRuntime
import PrimeFiltration.PeriodTowerNotes

namespace PrimeFiltration.OneField

open QL QL.P01
open scoped ENNReal

set_option maxHeartbeats 5000000 in
theorem periodTopHighRuntime_notes (cs : ℕ) :
    ∃ C a e : ℕ,
      Vegas (periodTopClosedCtx C a) (fun _ => QL.gaussian cs)
        (fun x => x.1.closedHigher x.2)
        (fun x => IsFiltrationOver x.1.toPeriodTopFieldInput.basis x.1.input.lattice x.1.lattice)
        (fun x => ↑(periodTopClosedFactor C a e x)) ∧
      (∀ (x : PeriodTopHighInput),
        (x.1.closedHigher x.2).Asks (baseAns cs)
          (OnInstance (max (x.1.samplingDim x.2) (periodTopTowerShare C a x)))) ∧
      ∃ N, PBd (periodTopClosedCtx C a) N ∧ ∀ x : PeriodTopHighInput,
        (x.1.closedHigher x.2).Notes (baseAns cs) (fun v => v.size ≤ N x) := by
  obtain ⟨C,room⟩ := periodTowerProperRoom_le
  obtain ⟨R,a₀,e,resource⟩ := periodTowerRunResources_exists cs
  obtain ⟨a₁,e₁,notes⟩ := periodTowerRunNotes_bounded cs
  obtain ⟨outer,N₀,hN₀,outerNotes⟩ := periodTopHigh_vegas_notes cs
  let a := max a₀ a₁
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
  have lift {M H : ℕ} {j} (hj : j ≤ a) (fit : (M+2)^a ≤ H) : (M+2)^j ≤ H :=
    (Nat.pow_le_pow_right (by omega) hj).trans fit
  have res {p M H : ℕ} (fit : (M+2)^a ≤ H) :=
    resource (p := p) (lift (le_max_left a₀ a₁) fit)
  refine ⟨C,a,e,periodTopTowerAnswer_vegas cs (x := id) (outer.le ctx) hH depth cap covers (@res),?_,?_⟩
  · obtain ⟨power,size⟩ := periodTowerCorrect_uniform
    intro x
    have ans := x.1.openHigher_abides x.2 cs power size
    unfold PeriodTopInstance.closedHigher
    refine Alg.Asks.answer_asked (fun q _ => periodTowerRun_sure cs _ q)
      (fun q h => OnInstance.mono (le_max_left _ _) q (ans.asks (.inl q) h)) fun q h => ?_
    have pq := (ans.asks (.inr q) h).1
    have r := res (cap x) (covers x) x.1.stage q pq (1+leafCount q.1) le_rfl
    exact r.2.2.mono fun r hr => OnInstance.mono (le_max_right _ _) r hr.1
  · obtain ⟨power,size⟩ := periodTowerCorrect_uniform
    obtain ⟨R₀,Y,Q,O,Z,hY,hQ,hO,hZ,runs⟩ := (outer.le ctx).runs
    let N (x : Γ.ι) := max (N₀ x) (H x * (max (1+Q x) (H x)) ^ e₁)
    have hN : PBd Γ N := (hN₀.le ctx).max (hH.mul (((PBd.const 1).add hQ).max hH |>.pow e₁))
    refine ⟨N,hN,?_⟩
    intro x
    have own : (x.1.openHigher x.2).Notes ((QL.gaussian cs).add (periodTowerCorrect x.1.stage)).ans
        (fun v => v.size ≤ N x) :=
      (outerNotes x).mono fun _ hv => hv.trans (le_max_left _ _)
    have ans := x.1.openHigher_abides x.2 cs power size
    unfold PeriodTopInstance.closedHigher
    refine own.answer_asked (fun q _ => periodTowerRun_sure cs _ q) fun q h => ?_
    have pq := (ans.asks (.inr q) h).1
    have short : leafCount q.1 ≤ Q x := by
      have bound := (runs x).asks (.inr q) h
      change ((_ : QL.BinaryTree) ⫶ enc q.1).size ≤ Q x at bound
      exact (Nat.le_add_left _ _).trans bound
    have child := notes (lift (le_max_right a₀ a₁) (cap x)) (covers x) x.1.stage q pq
      (max (1+Q x) (H x)) ((Nat.add_le_add_left short 1).trans (le_max_left _ _)) (le_max_right _ _)
    exact child.mono fun _ h => h.trans (le_max_right (N₀ x) _)

end PrimeFiltration.OneField
