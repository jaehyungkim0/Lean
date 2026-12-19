import SubexponentialFiltration.PackedPlaneAttempt
import SubexponentialFiltration.PackedLineGuarantee

namespace SubexponentialFiltration

open QL QL.P01 QL.RankTwo PrimeFiltration OneField NumberField Matrix Module
open scoped ENNReal

set_option maxHeartbeats 5200000 in
theorem packedPlaneAttempt_spec (o : SmoothTowerOrigin) (v₀ : Place (o.field (weakTowerStage o)))
    (w : WrittenShearQuery (weakTowerDegree o)) (valid : ValidShear w) (aspect : 1 ≤ w.1) :
    let s := weakTowerStage o
    let T := o.multiplication s
    let one := o.unit s
    let quality := 4*(weakInstanceQuality o (weakInstanceDepth o) : ℚ)
    let run := packedPlaneAttempt o w
    run.Sure ⊤ (fun out => ∀ a ∈ out, Sum.elim
      (tablePlaneFormAccept T one quality w) (tablePlaneLineAccept T one w) a) ∧
      run.prob gauss (· = none) ≤ 1/8 := by
  classical
  intro s T one quality run
  let m := o.conductor
  let n := o.index s
  let N := m.totient
  let k := weakInstanceBlock o
  let p := leastCyclotomicSplitPrime m
  let _prime : Fact p.Prime := ⟨(leastCyclotomicSplitPrime_spec m).1⟩
  let line := packedLine o p w
  let hp := leastCyclotomicSplitPrime_coprime m
  let split := (leastCyclotomicSplitPrime_spec m).2
  let F := o.field s
  let θ := o.rationalBasis s
  let root := o.primitive
  let B := o.basis s
  let hB := o.basis_value s
  let hT := o.basis_product s
  let hOne := o.basis_unit s
  let D₀ := o.coordinates s
  let cols := o.basis_coordinates s
  obtain ⟨hN,hn,hm⟩ := weakTowerOrigin_arithmetic o
  have short (v : Place F) i : |v (B i : F)| ≤ m := (hB i).symm ▸ o.basis_short s v i
  let q := decodeShear θ w valid
  let x := tableWrittenFreePlane T one w
  let X := 4*w.2.2
  let A := weakInstanceQuality o (weakInstanceDepth o)
  have enc : IsEncodingOf θ x q.data.lat := decodeShear_freePlane hT B hB one hOne w valid
  have hX : 1 ≤ X := by dsimp only [X]; linarith [valid.2.2]
  have deg : q.data.lat.deg ≤ 0 := (deg_plane q.r_pos q.t).le
  have fullForm : ∀ H, generalFormAccept T x (A : ℚ) X H → tablePlaneFormAccept T one quality w H := by
    intro H h
    apply (planeFormAccept_iff hT one hOne B hB quality w valid H).mpr
    have proof := (generalFormAccept_iff hT B hB x q.data enc v₀ _ _ _ (writtenParentRows_span x enc)).mp h
    refine ⟨proof.1,proof.2.1,?_⟩
    change TotLe (H.map θ.equivFun.symm) (((quality*w.2.2 : ℚ) : F) • q.gram)
    have hscale : quality*w.2.2 = (A : ℚ)*X := by dsimp only [quality,A,X]; ring
    rw [hscale]
    exact proof.2.2
  let trial := packedScheduledPlane o (x,X)
  have v : ValidGeneralPlane θ (x,X) := ⟨hX,q.data,enc,deg⟩
  have fs : trial.Sure ⊤ (fun out => ∀ H ∈ out, generalFormAccept T x (A : ℚ) X H) :=
    (packedScheduledPlane_sure o (x,X) ⊤).mono (fun _ h H mem => (h H mem).1)
  have lawEq := packedScheduledPlane_wp o (x,X) v gauss
    (fun h => @ite ℝ≥0∞ (h = none) (Classical.propDecidable _) 1 0)
  have sound := packedLine_sound o p w
  have complete := packedLine_probability o p hp split v₀ w valid aspect
  constructor
  · change (trial.bind _).Sure ⊤ _
    refine Alg.Sure.bind fs ?_
    intro out ok
    cases out with
    | none =>
      refine Alg.Sure.bind sound fun b hb => Alg.Sure.pure ?_
      cases b
      · simp
      · intro a mem
        have eq := Option.some.inj (show some (Sum.inr _) = some a from mem)
        subst a
        exact hb _ rfl
    | some H => exact Alg.Sure.pure (by simpa using fullForm H (ok H rfl))
  · change (trial.bind _).prob gauss (· = none) ≤ 1/8
    by_cases prom : planeMaximum q.lat ≤ q.kappa+Real.log 2
    · have law := scheduledPlane_probability (k := k) hN hn hm root B hB D₀ cols short hT one hOne v₀
        q.data x enc hX deg (fun W rank => by
          rw [plane_cutoff_padding valid.2.2]
          exact ((planeMaximum_spec q.lat deg).2.1 W rank).trans prom)
      have bound : trial.prob gauss (· = none) ≤ 1/8 := lawEq.le.trans law
      exact (Alg.prob_bind_le (E := gauss.fn 0) (ans := gauss.ans) bound (r' := 0) (by
        intro a _ available
        cases a with
        | none => exact (available rfl).elim
        | some => simp)).trans_eq (add_zero _)
    · apply Alg.prob_bind_le_of_forall (E := gauss.fn 0) (ans := gauss.ans)
      intro a _
      cases a with
      | some => simp
      | none =>
        change (line.bind (fun b => pure (b.map Sum.inr))).prob gauss (· = none) ≤ _
        rw [show (line.bind (fun b => pure (b.map Sum.inr))).prob gauss (· = none) =
          line.prob gauss (fun b => b.map (Sum.inr (α := WrittenPlaneForm (n+1))) = none) from rfl]
        refine (Alg.prob_mono (ans := gauss.ans) (fun a _ eq => ?_)).trans (complete (lt_of_not_ge prom))
        cases a <;> simp_all

theorem packedPlaneAttempt_correct (o : SmoothTowerOrigin) (v₀ : Place (o.field (weakTowerStage o)))
    {Θ : ℕ} (pol : IsPow2 (Θ : ℚ)) (t : Fin (weakTowerDegree o) → ℚ) :
    let run := packedPlaneAttempt o (writtenImprovementPlaneQuery Θ t)
    run.Sure ⊤ (fun out => ∀ a ∈ out, WrittenPlaneReply.Correct (o.rationalBasis (weakTowerStage o))
      Θ pol (primePowerTowerQuality o.conductor (schedulerCap fullPlaneExponent o.conductor) : ℚ) t a) ∧
      run.prob gauss (· = none) ≤ 1/8 := by
  let s := weakTowerStage o
  let m := o.conductor
  let w := writtenImprovementPlaneQuery Θ t
  let θ := o.rationalBasis s
  let q := writtenImprovementPlaneRead θ Θ pol t
  have valid : ValidShear w := ⟨q.r_pow,q.x_pow,q.one_le_x⟩
  have aspect : 1 ≤ w.1 := by
    have pos : 0 < (Θ : ℚ) := by exact_mod_cast pol.pos
    have one : 1 ≤ Θ := Nat.succ_le_of_lt (by exact_mod_cast pos)
    change (1 : ℚ) ≤ (Θ : ℚ)^11
    exact one_le_pow₀ (by exact_mod_cast one)
  obtain ⟨sure,prob⟩ := packedPlaneAttempt_spec o v₀ w valid aspect
  refine ⟨?_,prob⟩
  intro a out reply mem
  have h := sure a out reply mem
  have hq : (4 : ℚ) * (weakInstanceQuality o (weakInstanceDepth o) : ℚ) ≤
      (primePowerTowerQuality m (schedulerCap fullPlaneExponent m) : ℚ) := by
    exact_mod_cast fullPlaneQuality_le_scheduler (n := weakTowerDegree o) (k := weakInstanceBlock o)
      (weakTowerOrigin_arithmetic o).1 (Nat.totient_le m)
  apply schedulerPlaneCorrect_of_quality θ pol t hq reply
  cases reply with
  | inl H => exact (planeFormAccept_iff (o.basis_product s) (o.unit s) (o.basis_unit s)
      (o.basis s) (o.basis_value s) _ w valid H).mp h
  | inr z => exact (planeLineAccept_iff (o.basis_product s) (o.unit s) (o.basis_unit s)
      (o.basis s) (o.basis_value s) w valid z).mp h

end SubexponentialFiltration
