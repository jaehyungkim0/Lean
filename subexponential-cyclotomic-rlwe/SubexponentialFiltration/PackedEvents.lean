import SubexponentialFiltration.PackedPlaneAttempt
import SubexponentialFiltration.PackedValueGuarantee
import SubexponentialFiltration.ChartEvents

namespace SubexponentialFiltration

open QL QL.P01 PrimeFiltration OneField
open scoped ENNReal

theorem packedPlane_eventBound_le (o : SmoothTowerOrigin) :
    weakTowerEventBound o (weakInstanceDepth o) ≤
      2*scheduledPlaneEvents o.conductor.totient (weakTowerDegree o) o.conductor (weakInstanceBlock o) := by
  unfold weakTowerEventBound scheduledPlaneEvents weakInstanceDepth
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ (by omega)

theorem packedProbe_events (o : SmoothTowerOrigin) (x : WrittenLattice (weakTowerDegree o) 2) (X : ℚ) :
    ((packedValueBody o x X).answer (packedScheduledPlane o)).events (.on ⊤) ≤
      (((weakTowerEventBound o (weakInstanceDepth o)+2)*
        valueProbeEvents (weakTowerDegree o) o.conductor (valueLastIndex o.conductor.totient valueDegreeExponent) : ℕ) : ℝ≥0∞) := by
  let B := weakTowerEventBound o (weakInstanceDepth o)
  let frame := packedValueBody o x X
  have run := valueProbeBody_events o.conductor (valueLastIndex o.conductor.totient valueDegreeExponent)
    (weakInstanceQuality o (weakInstanceDepth o)) (valueSwitchIndex o.conductor.totient valueDegreeExponent)
    (o.coordinates (weakTowerStage o)) (o.multiplication (weakTowerStage o)) (o.unit (weakTowerStage o)) x X
  let V := valueProbeEvents (weakTowerDegree o) o.conductor (valueLastIndex o.conductor.totient valueDegreeExponent)
  have total := Alg.total_le_of_events (t := frame) (ans := ⊤) (p := Sum.elim (fun _ => 0) (fun _ => B))
    (m := B) (n := V) (by rintro (r|r) _; exacts [Nat.zero_le _,le_rfl]) run
  have law : ((⊤ : AllowedAnswers SamplingAndCoins).add
      (⊤ : AllowedAnswers (generalPlaneSig (weakTowerDegree o)))) = (⊤ : AllowedAnswers (PlaneBodySig (weakTowerDegree o))) := by
    funext r a
    cases r <;> rfl
  have frameEvents : frame.events (.on ((⊤ : AllowedAnswers SamplingAndCoins).add
      (⊤ : AllowedAnswers (generalPlaneSig (weakTowerDegree o))))) ≤ V := law.symm ▸ run
  have paid := Alg.events_answer (t := frame) (g := packedScheduledPlane o)
    (ans := ⊤) (ans' := ⊤) (d := fun _ => B) (n := V) (m := B*V) frameEvents
    (fun _ _ _ _ => trivial) (fun r _ => packedScheduledPlane_events o r) (law.symm ▸ total)
  refine paid.trans (Nat.cast_le.2 ?_)
  change V+B*V ≤ (B+2)*V
  rw [Nat.add_mul,Nat.mul_comm 2]
  omega

theorem packedValue_events (o : SmoothTowerOrigin) (x : WrittenLattice (weakTowerDegree o) 2) :
    (packedValue o x).events (.on ⊤) ≤
      1+(valueHorizon (o.multiplication (weakTowerStage o)) x+1 : ℝ≥0∞)*
        (1+(weakTowerEventBound o (weakInstanceDepth o)+2 : ℝ≥0∞)*
          valueProbeEvents (weakTowerDegree o) o.conductor (valueLastIndex o.conductor.totient valueDegreeExponent)) := by
  unfold packedValue
  apply planeValueGrid_events
  intro X
  exact (packedProbe_events o x X).trans_eq (by push_cast; rfl)

theorem amplifyValueLoop_events {S : Interface} (trial : Alg S (Option ℚ)) {E : ℝ≥0∞}
    (events : trial.events (.on ⊤) ≤ E) (j : ℕ) :
    (amplifyValueLoop trial j).events (.on ⊤) ≤ 1+(j : ℝ≥0∞)*(1+E) := by
  have bound (s : Option ℚ) :
      (Alg.forEach (List.replicate j ()) s fun _ curr =>
        trial.bind fun reply => Alg.step [] (mergeValue curr reply)).events (.on ⊤) ≤ 1+(j : ℝ≥0∞)*(1+E) := by
    induction j generalizing s with
    | zero => simp [Alg.events, Alg.wp_forEach_nil (Alg.good_on _ _)]
    | succ d ih =>
      simp only [Alg.events,List.replicate_succ,Alg.wp_forEach_cons (Alg.good_on _ _),Nat.cast_succ,Alg.wp_bind,Alg.wp_step]
      have le := Alg.wp_bind_le (Alg.good_on (S := S) ⊤ 1) (t := trial) (τ := 1) events
        (fun a _ => ih (mergeValue s a))
      exact (add_le_add_right le 1).trans_eq (by ring)
  exact bound none

theorem forEachEventsBound {S : Interface} {α σ : Type}
    {l : List α} {s : σ} {k : α → σ → Alg S σ} (I : List α → σ → Prop)
    (initial : I [] s)
    (keep : ∀ u a v s, l = u ++ a :: v → I u s → (k a s).Sure ⊤ (I (u ++ [a])))
    {E : ℝ≥0∞} (budget : ∀ u a v s, l = u ++ a :: v → I u s → (k a s).events (.on ⊤) ≤ E) :
    (Alg.forEach l s k).events (.on ⊤) ≤ 1+(l.length : ℝ≥0∞)*(1+E) := by
  induction l generalizing I s with
  | nil => simp [Alg.events,Alg.wp_forEach_nil (Alg.good_on _ _)]
  | cons a l ih =>
    let I' u := I (a::u)
    have tail (r : σ) (trace : (k a s).Out ⊤ r) :
        (Alg.forEach l r k).events (.on ⊤) ≤ 1+(l.length : ℝ≥0∞)*(1+E) :=
      ih I' (keep [] a l s rfl initial r trace)
        (fun u b v r eq inv => keep (a::u) b v r (by simp [eq]) inv)
        (fun u b v r eq inv => budget (a::u) b v r (by simp [eq]) inv)
    have le := Alg.wp_bind_le (Alg.good_on (S := S) ⊤ 1) (t := k a s) (τ := 1)
      (budget [] a l s rfl initial) tail
    rw [Alg.events,Alg.wp_forEach_cons (Alg.good_on _ _)]
    refine (add_le_add_right le 1).trans_eq ?_
    simp only [List.length_cons,Nat.cast_succ]
    ring

theorem trackResidueLineLoop_events {S : Interface} (p : ℕ) (hp : 1 < p)
    (score : ℕ → ResidueLine → Alg S (Option ℚ)) (depth : ℕ) {E : ℝ≥0∞}
    (bound : ∀ e ≤ depth+1, ∀ a, ValidResidueLine p e a → (score e a).events (.on ⊤) ≤ E) :
    (trackResidueLineLoop p score depth).events (.on ⊤) ≤
      (depth+1 : ℝ≥0∞)*(2+(p+1 : ℝ≥0∞)*(1+E)) := by
  let W := 1+(p+1 : ℝ≥0∞)*(1+E)
  let l := List.range' 1 depth
  let I (u : List ℕ) (r : Option ResidueLine) := ∀ a ∈ r, ValidResidueLine p (u.length+1) a
  let first := selectResidueChart (baseResidueLines p) (score 1)
  have baseValid a (mem : a ∈ baseResidueLines p) :=
    (mem_baseResidueLines (Nat.zero_lt_of_lt hp) a).mp mem
  have paid : first.events (.on ⊤) ≤ W := by
    simpa only [first,W,baseResidueLines_length,Nat.cast_add,Nat.cast_one] using
      (selectResidueChart_events (baseResidueLines p) (score 1) (fun a ha => bound 1 (by omega) a (baseValid a ha)))
  have index (u : List ℕ) (j : ℕ) (v : List ℕ) (eq : l = u ++ j :: v) : j = u.length+1 ∧ 1 ≤ j ∧ j ≤ depth := by
    have h := congrArg (fun xs : List ℕ => xs[u.length]?) eq
    have len := congrArg List.length eq
    simp [l] at len
    rw [List.getElem?_range' (by omega : u.length < depth), List.getElem?_append_right (by omega)] at h
    simp at h
    omega
  have lift u j v {a b : ResidueLine} (eq : l = u ++ j :: v) (inv : I u (some a))
      (mem : b ∈ liftResidueLines p j a) : ValidResidueLine p (j+1) b := by
    obtain ⟨ix,lo,_⟩ := index u j v eq
    exact ((mem_liftResidueLines hp lo (ix.symm ▸ inv a rfl) b).mp mem).1
  have step u j v r (eq : l = u ++ j :: v) (inv : I u r) :
      (residueTrackStep p score j r).Sure ⊤ (I (u ++ [j])) := by
    cases r with
    | none => exact .pure (by simp [I])
    | some a =>
      exact (selectResidueChart_mem _ _ _).mono fun _ good b mem => by
        have ib := lift u j v eq inv (good b mem)
        rw [(index u j v eq).1] at ib
        simpa only [I,List.length_append,List.length_singleton] using ib
  have work u j v r (eq : l = u ++ j :: v) (inv : I u r) :
      (residueTrackStep p score j r).events (.on ⊤) ≤ W := by
    cases r with
    | none => simp [residueTrackStep,Alg.events,W]
    | some a =>
      have b := selectResidueChart_events (liftResidueLines p j a) (score (j+1))
        (fun b hb => bound (j+1) (Nat.add_le_add_right (index u j v eq).2.2 1) b (lift u j v eq inv hb))
      exact b.trans (by simp only [liftResidueLines_length,W]; gcongr; exact le_self_add)
  have finish a (out : first.Out ⊤ a) : (Alg.forEach l a (residueTrackStep p score)).events (.on ⊤) ≤
      1+(depth : ℝ≥0∞)*(1+W) := by
    have h := forEachEventsBound I (s := a) (E := W)
      (fun b mb => baseValid b (selectResidueChart_mem _ _ _ _ out b mb)) step work
    rwa [show l.length = depth by simp [l]] at h
  change (first.bind _).events (.on ⊤) ≤ _
  exact (Alg.wp_bind_le (Alg.good_on ⊤ 1) paid finish).trans_eq (by unfold W; ring)

theorem packedWrittenCharts_events (o : SmoothTowerOrigin) (p tries depth : ℕ) (hp : 1 < p)
    (x : WrittenLattice (weakTowerDegree o) 2) {H : ℕ}
    (grid : ∀ a ∈ splitRootList o.conductor p, ∀ e ≤ depth+1, ∀ t, ValidResidueLine p e t →
      valueHorizon (o.multiplication (weakTowerStage o)) (packedChartLattice o p a x e t) ≤ H) :
    let V := valueProbeEvents (weakTowerDegree o) o.conductor (valueLastIndex o.conductor.totient valueDegreeExponent)
    let B := weakTowerEventBound o (weakInstanceDepth o)
    let E := 1+(tries : ℝ≥0∞)*(2+(H+1 : ℝ≥0∞)*(1+(B+2 : ℝ≥0∞)*V))
    (packedWrittenCharts o p tries depth x).events (.on ⊤) ≤
      1+((splitRootList o.conductor p).length : ℝ≥0∞)*
        (1+(depth+1 : ℝ≥0∞)*(2+(p+1 : ℝ≥0∞)*(1+E))) := by
  intro V B E
  unfold packedWrittenCharts
  refine events_mapTry fun a ha => trackResidueLineLoop_events p hp _ depth ?_
  intro e he t ht
  unfold packedChart
  refine (amplifyValueLoop_events _ (packedValue_events o _) tries).trans ?_
  unfold E V B
  refine add_le_add le_rfl (mul_le_mul' le_rfl ?_)
  rw [← one_add_one_eq_two, add_assoc]
  refine add_le_add le_rfl (add_le_add le_rfl (mul_le_mul' ?_ le_rfl))
  exact add_le_add (by exact_mod_cast grid a ha e he t ht) le_rfl

end SubexponentialFiltration
