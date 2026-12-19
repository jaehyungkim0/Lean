import SubexponentialFiltration.PlaneCalls
import QL.Gauss.Form.SamplingInstance

namespace SubexponentialFiltration

open QL
open scoped ENNReal

theorem gauss_nonempty_all (q : SamplingAndCoins.Query) : (gauss q).Nonempty := by
  cases q with
  | inl q =>
    change (gaussOn ⊤ q).Nonempty
    by_cases h : q.Valid
    · obtain ⟨μ,close,_⟩ := h.exists_close_typical
      exact ⟨μ,fun _ => close, fun _ _ => trivial⟩
    · exact ⟨PMF.pure 0,fun hv => (h hv).elim,fun _ _ => trivial⟩
  | inr q =>
    change (Laws.fair q).Nonempty
    exact Set.singleton_nonempty _

def planePossibleLaws {n : ℕ} (L : Laws SamplingAndCoins)
    (call : GeneralPlaneRequest n → Alg SamplingAndCoins (Option (WrittenPlaneForm n))) :
    Laws (generalPlaneSig n) := fun q => {μ | (call q).Below L μ}

theorem planePossibleLaws_probability {n : ℕ} {L : Laws SamplingAndCoins}
    {call : GeneralPlaneRequest n → Alg SamplingAndCoins (Option (WrittenPlaneForm n))}
    {q : GeneralPlaneRequest n} {μ : PMF (Option (WrittenPlaneForm n))}
    (hm : μ ∈ planePossibleLaws L call q) (bad : Option (WrittenPlaneForm n) → Prop) :
    ENNReal.ofReal (μ.prob {a | bad a}) ≤ (call q).prob L bad := by
  rw [PMF.ofReal_pr]
  exact Alg.Below.le_prob hm bad

theorem planePossibleLaws_sound {n : ℕ} {L : Laws SamplingAndCoins}
    {call : GeneralPlaneRequest n → Alg SamplingAndCoins (Option (WrittenPlaneForm n))}
    {q : GeneralPlaneRequest n} {μ : PMF (Option (WrittenPlaneForm n))}
    (hm : μ ∈ planePossibleLaws L call q) {good : Option (WrittenPlaneForm n) → Prop}
    (sure : (call q).Sure L.ans good) (a : Option (WrittenPlaneForm n)) (ha : μ a ≠ 0) :
    good a := sure a (Alg.Below.out hm ha)

theorem closePlaneBody_probability {n : ℕ} {α : Type}
    (call : GeneralPlaneRequest n → Alg SamplingAndCoins (Option (WrittenPlaneForm n)))
    (body : Alg (PlaneBodySig n) α) {E : ℕ} (bounded : ∀ w, (call w).events (.on ⊤) ≤ E)
    (bad : α → Prop) :
    (closePlaneBody call body).prob gauss bad ≤
      body.prob (gauss.add (planePossibleLaws gauss call)) bad := by
  apply Alg.prob_subst_le
  intro q _ f
  cases q with
  | inl q => rfl
  | inr w =>
    have h : (call w).Among gauss (planePossibleLaws gauss call w) :=
      Alg.Among.of_below (fun i _ => gauss_nonempty_all i) (fun _ _ _ => trivial)
        (bounded w) (fun _ e => e)
    exact Alg.Among.le_fn (L' := planePossibleLaws gauss call) (q := w) h f

/-- A uniform finite bound suffices to construct the family of
possible laws of every nested call, including off-promise calls. -/
theorem closePlaneCalls_possibleLaws {n : ℕ}
    (base : GeneralPlaneRequest n → Alg SamplingAndCoins (Option (WrittenPlaneForm n)))
    (improve : ℕ → GeneralPlaneRequest n → Alg (PlaneBodySig n) (Option (WrittenPlaneForm n)))
    {B E : ℕ} (b : ∀ q, (base q).events (.on ⊤) ≤ B)
    (h : ∀ j q, (improve j q).events (.on ⊤) ≤ E) (j : ℕ) (q : GeneralPlaneRequest n) :
    (closePlaneCalls base improve (j+1) q).prob gauss (· = none) ≤
      (improve j q).prob (gauss.add (planePossibleLaws gauss (closePlaneCalls base improve j))) (· = none) := by
  apply closePlaneCalls_step_among
  intro w
  exact Alg.Among.of_below (fun i _ => gauss_nonempty_all i) (fun _ _ _ => trivial)
    (closePlaneCalls_events base improve b h j w) (fun _ e => e)

end SubexponentialFiltration
