import SubexponentialFiltration.ValueEvents
import SubexponentialFiltration.ScheduledLine

namespace SubexponentialFiltration

open QL QL.P01 PrimeFiltration OneField Matrix
open scoped ENNReal

theorem amplifyValue_events {S : Interface} {trial : Alg S (Option ℚ)}
    {E : ℝ≥0∞} (hE : trial.events (.on ⊤) ≤ E) (j : ℕ) :
    (amplifyValue trial j).events (.on ⊤) ≤ j*E := by
  induction j with
  | zero => simp [amplifyValue,Alg.events]
  | succ j ih =>
    rw [amplifyValue,Nat.cast_succ,add_mul,one_mul,add_comm]
    exact events_bind hE fun _ => events_bind_step ih

theorem selectResidueChart_events {S : Interface} (l : List ResidueLine)
    (score : ResidueLine → Alg S (Option ℚ)) {E : ℝ≥0∞}
    (hE : ∀ a ∈ l, (score a).events (.on ⊤) ≤ E) :
    (selectResidueChart l score).events (.on ⊤) ≤ 1+l.length*(1+E) :=
  events_bind_step (events_mapTry hE)

private theorem selectResidueChart_mem {S : Interface} (l : List ResidueLine)
    (score : ResidueLine → Alg S (Option ℚ)) :
    (selectResidueChart l score).Sure ⊤ (fun o => ∀ a ∈ o, a ∈ l) := by
  intro o trace a mem
  unfold selectResidueChart at trace
  obtain ⟨values,_,ret⟩ := Alg.out_bind.mp trace
  have h := Alg.out_step.mp ret
  have e : o = some a := mem
  rw [e] at h
  obtain ⟨vals,_,max⟩ := Option.bind_eq_some_iff.mp h.symm
  obtain ⟨best,bestEq,bestVal⟩ := Option.map_eq_some_iff.mp max
  obtain ⟨j,hj,eq⟩ := List.getElem_of_mem ((selectMaxChart_spec _).2 best bestEq).1
  have left : j < l.length := by rw [List.length_zip] at hj; omega
  have law := congrArg Prod.fst eq
  rw [List.getElem_zip] at law
  exact bestVal ▸ law ▸ List.getElem_mem left

theorem trackResidueLine_events {S : Interface} (p : ℕ) (hp : 1 < p)
    (score : ℕ → ResidueLine → Alg S (Option ℚ)) (depth : ℕ) {E : ℝ≥0∞}
    (hE : ∀ e ≤ depth+1, ∀ a, ValidResidueLine p e a → (score e a).events (.on ⊤) ≤ E) :
    (trackResidueLine p score depth).Sure ⊤ (fun o => ∀ a ∈ o, ValidResidueLine p (depth+1) a) ∧
      (trackResidueLine p score depth).events (.on ⊤) ≤ (depth+1)*(1+(p+1)*(1+E)) := by
  induction depth with
  | zero =>
    have valid a (ha : a ∈ baseResidueLines p) :=
      (mem_baseResidueLines (show 0 < p by omega) a).mp ha
    refine ⟨(selectResidueChart_mem _ _).mono (fun _ h a ha => valid a (h a ha)),?_⟩
    simpa only [trackResidueLine,baseResidueLines_length,Nat.cast_zero,zero_add,one_mul,Nat.cast_add,
      Nat.cast_one] using (selectResidueChart_events (baseResidueLines p) (score 1)
        (fun a ha => hE 1 (by omega) a (valid a ha)))
  | succ j ih =>
    obtain ⟨sure,events⟩ := ih (fun e he a ha => hE e (by omega) a ha)
    have valid {prev a : ResidueLine} (rim : ValidResidueLine p (j+1) prev)
        (inLift : a ∈ liftResidueLines p (j+1) prev) : ValidResidueLine p (j+2) a :=
      ((mem_liftResidueLines hp (by omega) rim a).mp inLift).1
    constructor
    · rw [trackResidueLine]
      refine Alg.Sure.bind sure ?_
      intro o ok
      cases o with
      | none => exact Alg.Sure.pure (by simp)
      | some a =>
        exact (selectResidueChart_mem _ _).mono (fun _ h b hb => valid (ok a rfl) (h b hb))
    · rw [trackResidueLine,Nat.cast_succ,add_mul,one_mul]
      refine Alg.wp_bind_le (Laws.good _ _) events ?_
      intro o trace
      cases o with
      | none => exact zero_le
      | some a =>
        have bound := selectResidueChart_events (liftResidueLines p (j+1) a) (score (j+2))
          (fun b hb => hE (j+2) (by omega) b (valid (Alg.Sure.of_top sure _ trace _ rfl) hb))
        rw [liftResidueLines_length] at bound
        exact bound.trans (by gcongr; exact le_self_add)

theorem collectWrittenCharts_events [Part3.Apps] [Pow2Rule] {n N₀ : ℕ}
    (N m k p tries depth : ℕ) [NeZero m] (hp : 1 < p) (D₀ : Matrix (Fin N₀) (Fin (n+1)) ℚ)
    (c : Fin (n+1) → List ℤ) (unit : Fin (n+1) → ℤ)
    (T : Fin (n+1) → Fin (n+1) → Fin (n+1) → ℚ) (one : Fin (n+1) → ℚ)
    (x : WrittenLattice (n+1) 2) {H : ℕ}
    (cap : ∀ a ∈ splitRootList m p, ∀ e ≤ depth+1, ∀ t, ValidResidueLine p e t →
      valueHorizon T (writtenChartAt m p a (e-1) c unit T one x t).2 ≤ H) :
    let E : ℝ≥0∞ := tries*scheduledValueEvents (n := n+1) N m k H
    (collectWrittenCharts N m k p tries depth D₀ c unit T one x).events (.on ⊤) ≤
      1+(splitRootList m p).length*(1+(depth+1)*(1+(p+1)*(1+E))) := by
  intro E
  unfold collectWrittenCharts
  apply events_mapTry
  intro a ha
  refine (trackResidueLine_events p hp _ depth ?_).2
  intro e he t ht
  unfold scheduledChart
  apply amplifyValue_events
  refine (scheduledValue_events N m k D₀ T one _).trans (Nat.cast_le.mpr ?_)
  unfold scheduledValueEvents
  gcongr
  exact cap a ha e he t ht

end SubexponentialFiltration
