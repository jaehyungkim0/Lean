import PrimeFiltration.SmoothTotientTowerCorrectSize
import PrimeFiltration.PeriodTowerForwardCost

namespace PrimeFiltration

open QL QL.P01 QL.Boot QL.Approx Module NumberField OneField
open scoped ENNReal

private def smoothForwardRead {p cap n Θ : ℕ} (pow : IsPow2 (Θ : ℚ))
    (quality : primePowerTowerQuality p cap ≤ Θ) (q : WrittenShearQuery n)
    (dom : WrittenImprovementPlaneInput (n*p) Θ q) : SmoothPlaneQuery p cap n :=
  ⟨(Θ,q.2.1),pow,quality,(periodTowerForwardData_query dom).symm ▸ dom⟩

theorem smoothPlaneForward_inl {p cap n Θ : ℕ} (pow : IsPow2 (Θ : ℚ))
    (quality : primePowerTowerQuality p cap ≤ Θ) (q : SamplingAndCoins.Query) :
    smoothPlaneForward (n := n) pow quality (.inl q) =
      Alg.ask (S := SamplingAndCoins ⊞ smoothPlaneSig p cap n) (.inl q) := rfl

private theorem smoothPlaneForward_inr {p cap n Θ : ℕ} (pow : IsPow2 (Θ : ℚ))
    (quality : primePowerTowerQuality p cap ≤ Θ) (q : WrittenShearQuery n)
    (dom : WrittenImprovementPlaneInput (n*p) Θ q) :
    smoothPlaneForward pow quality (.inr q) =
      Alg.ask (S := SamplingAndCoins ⊞ smoothPlaneSig p cap n) (.inr (smoothForwardRead pow quality q dom)) := by
  classical
  change (if valid : WrittenImprovementPlaneInput (n*p) Θ q then
    Alg.ask (S := SamplingAndCoins ⊞ smoothPlaneSig p cap n) (.inr (smoothForwardRead pow quality q valid))
    else pure (.inr (0 : Fin n → ℚ))) = _
  rw [dite_eq_left dom]

theorem smoothPlaneForward_feas {Γ : Ctx} {p cap n Θ D : Γ.ι → ℕ} (cs power : ℕ)
    {K : Γ.ι → Type} [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    {F : ∀ i, IntermediateField ℚ (K i)} [∀ i, IsTotallyReal (F i)]
    {θ : ∀ i, Basis (Fin (n i)) ℚ (F i)}
    (pow : ∀ i, IsPow2 (Θ i : ℚ)) (quality : ∀ i, primePowerTowerQuality (p i) (cap i) ≤ Θ i)
    (size : ∀ i (q : SmoothPlaneQuery (p i) (cap i) (n i)) a,
      smoothPlaneCorrect (θ i) q a →
      writtenPlaneAnswers (n i) power (writtenImprovementPlaneQuery q.1.1 q.1.2) a)
    (hΘ : Poly Γ Θ) :
    Feas (Γ.query (fun i => WrittenImprovementSig (n i)) fun i => WrittenImprovementCalls (n i*p i) (Θ i) (D i))
      (fun i => (baseAns cs).add (smoothPlaneCorrect (θ i.1))) fun i =>
        smoothPlaneForward (pow i.1) (quality i.1) i.2.1 := by
  refine Feas.query_add (Γ := Γ) (S := fun _ => SamplingAndCoins) (S' := fun i => writtenPlaneSig (n i))
    (T := fun i => SamplingAndCoins ⊞ smoothPlaneSig (p i) (cap i) (n i))
    (P := fun i => WrittenImprovementCalls (n i*p i) (Θ i) (D i))
    (ans := fun i => (baseAns cs).add (smoothPlaneCorrect (θ i)))
    (h := fun i => smoothPlaneForward (pow i) (quality i)) ?_ ?_
  · let Δ := Γ.query (fun _ => SamplingAndCoins) fun i q =>
      WrittenImprovementCalls (n := n i) (n i*p i) (Θ i) (D i) (.inl q)
    let q (i : Δ.ι) := i.2.1
    have hq : PolyT Δ fun i => InterfaceCode.q (q i) := Poly.query
    have small : QL.Small Δ (fun i => SamplingAndCoins.Answer (q i)) fun i => baseAns cs (q i) := by
      obtain ⟨B,bB,hB⟩ := exists_answers cs hq.2
      exact QL.Small.of_le bB fun i a ha => hB i (q i) le_rfl a ha
    have txt : Feas Δ (fun i => (baseAns cs).add (smoothPlaneCorrect (θ i.1))) fun i =>
        Alg.ask (S := SamplingAndCoins ⊞ smoothPlaneSig (p i.1) (cap i.1) (n i.1)) (.inl (q i)) :=
      Feas.ask ((PolyT.const _).cons hq) small
    exact txt.congr fun i => (smoothPlaneForward_inl (pow i.1) (quality i.1) (q i)).symm
  · let Δ := Γ.query (fun i => writtenPlaneSig (n i))
        fun i q => WrittenImprovementCalls (n i*p i) (Θ i) (D i) (.inr q)
    let q (i : Δ.ι) : WrittenShearQuery (n i.1) := i.2.1
    let r (i : Δ.ι) := smoothForwardRead (pow i.1) (quality i.1) (q i) i.2.2
    have hq : Poly Δ q := Poly.var
    have code : Poly Δ (fun i => (r i).1) := hΘ.weaken.mk hq.snd.fst
    have small : QL.Small Δ (fun i => WrittenPlaneReply (n i.1))
        (fun i a => smoothPlaneCorrect (θ i.1) (r i) a) := by
      apply QL.Small.of_le (((PBd.const 1).add hq.leafCount).pow power)
      intro i a correct
      have h := size i.1 (r i) a correct
      rw [show writtenImprovementPlaneQuery (r i).1.1 (r i).1.2 = q i from periodTowerForwardData_query i.2.2] at h
      exact h
    have txt : Feas Δ (fun i => (baseAns cs).add (smoothPlaneCorrect (θ i.1))) fun i =>
        Alg.ask (S := SamplingAndCoins ⊞ smoothPlaneSig (p i.1) (cap i.1) (n i.1)) (.inr (r i)) :=
      Feas.ask ((PolyT.const _).cons code) small
    exact txt.congr fun i => (smoothPlaneForward_inr (pow i.1) (quality i.1) (q i) i.2.2).symm


theorem smoothPlaneForward_written_sure {p cap n Θ D cs power : ℕ}
    {K : Type} [Field K] [NumberField K] {F : IntermediateField ℚ K} [IsTotallyReal F]
    (θ : Basis (Fin n) ℚ F) (pow : IsPow2 (Θ : ℚ)) (quality : primePowerTowerQuality p cap ≤ Θ)
    (size : ∀ q : SmoothPlaneQuery p cap n, ∀ a, smoothPlaneCorrect θ q a →
      writtenPlaneAnswers n power (writtenImprovementPlaneQuery q.1.1 q.1.2) a)
    (q : (WrittenImprovementSig n).Query) (dom : WrittenImprovementCalls (n*p) Θ D q) :
    (smoothPlaneForward pow quality q).Sure ((baseAns cs).add (smoothPlaneCorrect θ))
      (((baseAns cs).add (writtenPlaneAnswers n power)) q) := by
  cases q with
  | inl q => exact Alg.Sure.ask fun _ h => h
  | inr q =>
    have valid : WrittenImprovementPlaneInput (n*p) Θ q := dom
    rw [smoothPlaneForward_inr pow quality q valid]
    apply Alg.Sure.ask
    intro a h
    have bound := size (smoothForwardRead pow quality q valid) a h
    change writtenPlaneAnswers n power (writtenImprovementPlaneQuery Θ q.2.1) a at bound
    exact (show writtenImprovementPlaneQuery Θ q.2.1 = q from periodTowerForwardData_query valid) ▸ bound

theorem smoothPlaneForward_event {p cap n Θ D : ℕ}
    (pow : IsPow2 (Θ : ℚ)) (quality : primePowerTowerQuality p cap ≤ Θ)
    (q : (WrittenImprovementSig n).Query) (dom : WrittenImprovementCalls (n*p) Θ D q) :
    (smoothPlaneForward pow quality q).Event := by
  cases q with
  | inl q => rw [smoothPlaneForward_inl]; trivial
  | inr q => rw [smoothPlaneForward_inr pow quality q dom]; trivial

set_option maxHeartbeats 2000000 in
theorem smoothPlaneForward_events {p cap n Θ D cs : ℕ} {A : Type}
    {K : Type} [Field K] [NumberField K] {F : IntermediateField ℚ K} [IsTotallyReal F]
    (θ : Basis (Fin n) ℚ F) (pow : IsPow2 (Θ : ℚ)) (quality : primePowerTowerQuality p cap ≤ Θ)
    {code : Alg (WrittenImprovementSig n) A}
    (asks : code.Asks ⊤ (WrittenImprovementCalls (n*p) Θ D)) :
    (code.subst (smoothPlaneForward pow quality)).events ((QL.gaussian cs).add (smoothPlaneCorrect θ)).laws ≤
      code.events (gauss.add (Laws.on (smoothPlaneAllowed (p := p) (cap := cap) θ pow))) := by
  let L := gauss.add (Laws.on (smoothPlaneAllowed (p := p) (cap := cap) θ pow))
  let L' := ((QL.gaussian cs).add (smoothPlaneCorrect (p := p) (cap := cap) θ)).laws
  simp only [Alg.events, Alg.wp_subst]
  refine Alg.wp_mono_fn (L.good_top 1) le_rfl fun q reached f => ?_
  have dom := asks q reached
  cases q with
  | inl q =>
    rw [smoothPlaneForward_inl]
    change 1 + (⨆ μ ∈ L' (.inl q), ∑' a, μ a * f a) ≤ 1 + (⨆ μ ∈ L (.inl q), ∑' a, μ a * f a)
    exact add_le_add_right (biSup_mono (f := fun μ => ∑' a, μ a * f a) (gaussBits_subset cs q)) 1
  | inr q =>
    let valid : WrittenImprovementPlaneInput (n*p) Θ q := dom
    rw [smoothPlaneForward_inr pow quality q valid]
    let r := smoothForwardRead pow quality q valid
    change 1 + (⨆ μ ∈ L' (.inr r), ∑' a, μ a * f a) ≤ 1 + (⨆ μ ∈ L (.inr q), ∑' a, μ a * f a)
    have sub : L' (.inr r) ⊆ L (.inr q) := fun _ law a ha => law a ha
    exact add_le_add_right (biSup_mono (f := fun μ => ∑' a, μ a * f a) sub) 1


theorem smoothPlaneForward_asks {p cap n Θ D : ℕ}
    (pow : IsPow2 (Θ : ℚ)) (quality : primePowerTowerQuality p cap ≤ Θ)
    (ans : AllowedAnswers (SamplingAndCoins ⊞ smoothPlaneSig p cap n))
    (q : (WrittenImprovementSig n).Query) (dom : WrittenImprovementCalls (n*p) Θ D q) :
    (smoothPlaneForward pow quality q).Asks ans (Sum.elim (OnInstance D) fun r => r.1.1 = Θ) := by
  cases q with
  | inl q => rw [smoothPlaneForward_inl]; exact Alg.Asks.ask dom
  | inr q =>
    rw [smoothPlaneForward_inr pow quality q dom]
    exact Alg.Asks.ask rfl

end PrimeFiltration
