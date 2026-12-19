import SubexponentialFiltration.BinaryStage
import QL.Text.Alg.Law.Lawful
import QL.Text.Alg.Law.Among
import QL.Text.Alg.Cost.Events

namespace SubexponentialFiltration

open QL QL.P01 PrimeFiltration OneField

/-- Written general planes carry their own coefficient ideals and metric.
The cutoff is the exponential of twice the degree threshold. -/
abbrev GeneralPlaneRequest (n : ℕ) := WrittenLattice n 2 × ℚ

abbrev WrittenPlaneForm (n : ℕ) := WrittenCovariance (n := n) (r := 2)

@[reducible] def generalPlaneSig (n : ℕ) : Interface :=
  ⟨GeneralPlaneRequest n, fun _ => Option (WrittenPlaneForm n)⟩

abbrev PlaneBodySig (n : ℕ) := SamplingAndCoins ⊞ generalPlaneSig n

/-- Translate each independently rounded free-plane request to a
general written plane request, retaining the explicit failure reply. -/
noncomputable def liftShearCall {n : ℕ} (T : Fin n → Fin n → Fin n → ℚ) (one : Fin n → ℚ) :
    (q : (WrittenImprovementSig n).Query) → Alg (PlaneBodySig n) ((WrittenImprovementSig n).Answer q)
  | .inl q => Alg.ask (S := PlaneBodySig n) (.inl q)
  | .inr w =>
      (Alg.ask (S := PlaneBodySig n) (.inr (tableWrittenFreePlane T one w,w.2.2))).bind fun ans =>
        Alg.step [] (ans.elim (.inl 0) Sum.inl)

private def planeCallSubstitution {n : ℕ}
    (call : GeneralPlaneRequest n → Alg SamplingAndCoins (Option (WrittenPlaneForm n))) :
    (q : (PlaneBodySig n).Query) → Alg SamplingAndCoins ((PlaneBodySig n).Answer q)
  | .inl s => Alg.ask s
  | .inr q => call q

/-- Interpret the plane requests of a written body by the supplied
closed subroutine, leaving sampling calls in their original interface. -/
noncomputable def closePlaneBody {n : ℕ} {α : Type}
    (call : GeneralPlaneRequest n → Alg SamplingAndCoins (Option (WrittenPlaneForm n)))
    (t : Alg (PlaneBodySig n) α) : Alg SamplingAndCoins α :=
  t.subst (planeCallSubstitution call)

theorem closePlaneBody_sound {n : ℕ} {α : Type}
    (call : GeneralPlaneRequest n → Alg SamplingAndCoins (Option (WrittenPlaneForm n)))
    {t : Alg (PlaneBodySig n) α} {P : α → Prop} (sure : t.Sure ⊤ P) :
    (closePlaneBody call t).Sure ⊤ P :=
  Alg.Sure.subst (fun _ _ _ => trivial) sure

/-- Close a finite improvement recursion with a supplied written leaf.
The inner calls return to the parent before the next query. -/
noncomputable def closePlaneCalls {n : ℕ}
    (base : GeneralPlaneRequest n → Alg SamplingAndCoins (Option (WrittenPlaneForm n)))
    (improve : ℕ → GeneralPlaneRequest n → Alg (PlaneBodySig n) (Option (WrittenPlaneForm n))) :
    ℕ → GeneralPlaneRequest n → Alg SamplingAndCoins (Option (WrittenPlaneForm n))
  | 0, request => base request
  | level+1, request =>
      (improve level request).subst (planeCallSubstitution (closePlaneCalls base improve level))

/-- With the local exact tests in each body, nested calls preserve the
same output predicate on every answer transcript, including failed
child calls and arbitrary sampled data. -/
theorem closePlaneCalls_sound {n : ℕ}
    (base : GeneralPlaneRequest n → Alg SamplingAndCoins (Option (WrittenPlaneForm n)))
    (improve : ℕ → GeneralPlaneRequest n → Alg (PlaneBodySig n) (Option (WrittenPlaneForm n)))
    (good : ℕ → GeneralPlaneRequest n → WrittenPlaneForm n → Prop)
    (leaf : ∀ q, (base q).Sure ⊤ fun o => ∀ a ∈ o, good 0 q a)
    (body : ∀ j q, (improve j q).Sure ⊤ fun o => ∀ a ∈ o, good (j+1) q a)
    (j : ℕ) (q : GeneralPlaneRequest n) :
    (closePlaneCalls base improve j q).Sure ⊤ fun o => ∀ a ∈ o, good j q a := by
  cases j with
  | zero => exact leaf q
  | succ j =>
    exact Alg.Sure.subst (fun _ _ _ => trivial) (body j q)

open scoped ENNReal

/-- A bounded call is interpreted using the actual law of the closed
child computation. This uses fresh oracle samples at every call. -/
theorem closePlaneCalls_step_prob {n : ℕ}
    (base : GeneralPlaneRequest n → Alg SamplingAndCoins (Option (WrittenPlaneForm n)))
    (improve : ℕ → GeneralPlaneRequest n → Alg (PlaneBodySig n) (Option (WrittenPlaneForm n)))
    (j : ℕ) (q : GeneralPlaneRequest n) (L : Laws SamplingAndCoins)
    (childLaw : ∀ w, (closePlaneCalls base improve j w).Lawful L)
    (failure : Option (WrittenPlaneForm n) → Prop) :
    (closePlaneCalls base improve (j+1) q).prob L failure ≤
      (improve j q).prob (L.add (.one fun w => (closePlaneCalls base improve j w).law L)) failure := by
  apply Alg.prob_subst_le
  intro call _ f
  cases call with
  | inl s =>
    change (Alg.ask s).wp (L.fn 0) 0 f ≤ L.fn 0 s f
    rfl
  | inr w =>
    have hl := (childLaw w).dist f
    refine hl.trans_le ?_
    change _ ≤ (Laws.one (S := generalPlaneSig n) fun w => (closePlaneCalls base improve j w).law L).fn 0 w f
    rw [Laws.fn_one,Pi.zero_apply,zero_add]

/-- Replacement by the actual closed child works for a family of
admissible laws, so it also applies to bounded approximate samplers. -/
theorem closePlaneCalls_step_among {n : ℕ}
    (base : GeneralPlaneRequest n → Alg SamplingAndCoins (Option (WrittenPlaneForm n)))
    (improve : ℕ → GeneralPlaneRequest n → Alg (PlaneBodySig n) (Option (WrittenPlaneForm n)))
    (j : ℕ) (q : GeneralPlaneRequest n) (L : Laws SamplingAndCoins) (policy : Laws (generalPlaneSig n))
    (child : ∀ w, (closePlaneCalls base improve j w).Among L (policy w))
    (failure : Option (WrittenPlaneForm n) → Prop) :
    (closePlaneCalls base improve (j+1) q).prob L failure ≤
      (improve j q).prob (L.add policy) failure := by
  apply Alg.prob_subst_le
  intro call _ f
  cases call with
  | inl s => rfl
  | inr w =>
    change (closePlaneCalls base improve j w).wp (L.fn 0) 0 f ≤ policy.fn 0 w f
    exact Alg.Among.le_fn (L' := policy) (q := w) (child w) f

/-- Uniform event bounds on the node bodies close to a uniform bound
on the tree, including all answer transcripts. -/
theorem closePlaneCalls_events {n : ℕ}
    (base : GeneralPlaneRequest n → Alg SamplingAndCoins (Option (WrittenPlaneForm n)))
    (improve : ℕ → GeneralPlaneRequest n → Alg (PlaneBodySig n) (Option (WrittenPlaneForm n)))
    {B E : ℕ} (b : ∀ q, (base q).events (.on ⊤) ≤ B) (h : ∀ j q, (improve j q).events (.on ⊤) ≤ E)
    (j : ℕ) (q : GeneralPlaneRequest n) :
    (closePlaneCalls base improve j q).events (.on ⊤) ≤ (((B+1)*(2*E+2)^j : ℕ) : ℝ≥0∞) := by
  induction j generalizing q with
  | zero =>
    refine (b q).trans ?_
    simp
  | succ j ih =>
    let r : ℝ≥0∞ := (((B+1)*(2*E+2)^j : ℕ) : ℝ≥0∞)
    have r1 : 1 ≤ r := by
      have pos : 0 < (B+1)*(2*E+2)^j := by positivity
      have one : 1 ≤ (B+1)*(2*E+2)^j := pos
      dsimp [r]
      exact_mod_cast one
    have e := Alg.events_subst_le (ans := ⊤) (ans' := ⊤)
      (t := improve j q) (h := planeCallSubstitution (closePlaneCalls base improve j)) (r := r)
      (fun _ _ _ _ => trivial) (fun w _ => by
        cases w with
        | inl k => exact (Alg.events_ask (.on ⊤) k).trans r1
        | inr k => exact ih k)
    refine e.trans ((mul_le_mul' le_rfl (h j q)).trans ?_)
    calc
      _ ≤ (r+r)*(E : ℝ≥0∞) := mul_le_mul' (add_le_add le_rfl r1) le_rfl
      _ = r*(2*(E : ℝ≥0∞)) := by ring
      _ ≤ (r : ℝ≥0∞)*(2*E+2) := mul_le_mul' le_rfl le_self_add
      _ = _ := by
        dsimp [r]
        push_cast
        rw [pow_succ,mul_assoc]

end SubexponentialFiltration
