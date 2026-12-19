import PrimeFiltration.SmoothTotientTowerStep
import PrimeFiltration.SmoothTotientSchedulerApproximation
import PrimeFiltration.TowerProgram
import PrimeFiltration.PeriodTowerPlaneLaw

namespace PrimeFiltration

open QL QL.P01 QL.Approx QL.Boot Module NumberField OneField

/-- A child request contains a dyadic scale and a shear in the fixed
field basis. The conductor and step bound are shared by the tower. -/
abbrev SmoothPlaneQuery (p cap n : ℕ) :=
  {q : ℕ × (Fin n → ℚ) // IsPow2 (q.1 : ℚ) ∧ primePowerTowerQuality p cap ≤ q.1 ∧
    WrittenImprovementPlaneInput (n*p) q.1 (writtenImprovementPlaneQuery q.1 q.2)}

abbrev smoothPlaneSig (p cap n : ℕ) : Interface :=
  ⟨SmoothPlaneQuery p cap n, fun _ => WrittenPlaneReply n⟩

instance (p cap n : ℕ) : InterfaceCode (smoothPlaneSig p cap n) :=
  ⟨fun q => enc q.1, fun _ => inferInstanceAs (Enc (WrittenPlaneReply n))⟩

def smoothPlaneCorrect {p cap n : ℕ} {K : Type} [Field K] [NumberField K] {F : IntermediateField ℚ K} [IsTotallyReal F]
    (θ : Basis (Fin n) ℚ F) : AllowedAnswers (smoothPlaneSig p cap n) :=
  fun q => WrittenPlaneReply.Correct θ q.1.1 q.2.1 (primePowerTowerQuality p cap : ℚ) q.1.2

def smoothPlaneAllowed {p cap n Θ : ℕ} {K : Type} [Field K] [NumberField K] {F : IntermediateField ℚ K} [IsTotallyReal F]
    (θ : Basis (Fin n) ℚ F) (pow : IsPow2 (Θ : ℚ)) : AllowedAnswers (writtenPlaneSig n) :=
  fun q => WrittenPlaneReply.Correct θ Θ pow (primePowerTowerQuality p cap : ℚ) q.2.1

theorem smoothPlaneAllowed_failure {p cap n Θ : ℕ} {K : Type} [Field K] [NumberField K] {F : IntermediateField ℚ K} [IsTotallyReal F]
    (θ : Basis (Fin n) ℚ F) (pow : IsPow2 (Θ : ℚ)) (t : Fin n → ℚ)
    (μ : PMF (WrittenPlaneReply n))
    (law : μ ∈ (Laws.on (smoothPlaneAllowed (p := p) (cap := cap) θ pow)) (writtenImprovementPlaneQuery Θ t)) :
    μ.prob {a | ¬WrittenPlaneReply.Correct θ Θ pow (primePowerTowerQuality p cap : ℚ) t a} ≤ 0 := by
  apply le_of_eq
  apply PMF.pr_eq_zero
  intro a ina wrong
  exact wrong (law a ((PMF.mem_support_iff μ a).1 ina))

private def rebuiltPlaneQuery {p cap n Θ : ℕ} (q : WrittenShearQuery n)
    (pow : IsPow2 (Θ : ℚ)) (quality : primePowerTowerQuality p cap ≤ Θ)
    (dom : WrittenImprovementPlaneInput (n*p) Θ q) :
    SmoothPlaneQuery p cap n := by
  have reconstructed : writtenImprovementPlaneQuery Θ q.2.1 = q :=
    periodTowerForwardData_query dom
  exact ⟨(Θ,q.2.1),pow,quality,reconstructed.symm ▸ dom⟩

/-- Keep sampling calls in place and send a well-shaped plane query to
the lower stage with its scale and its written shear. -/
noncomputable def smoothPlaneForward {p cap n Θ : ℕ} (pow : IsPow2 (Θ : ℚ))
    (quality : primePowerTowerQuality p cap ≤ Θ) (q : (WrittenImprovementSig n).Query) :
    Alg (SamplingAndCoins ⊞ smoothPlaneSig p cap n) ((WrittenImprovementSig n).Answer q) := by
  classical
  cases q with
  | inl r => exact Alg.ask (S := SamplingAndCoins ⊞ smoothPlaneSig p cap n) (Sum.inl r)
  | inr r =>
    exact if dom : WrittenImprovementPlaneInput (n*p) Θ r then
      Alg.ask (S := SamplingAndCoins ⊞ smoothPlaneSig p cap n) (Sum.inr (rebuiltPlaneQuery r pow quality dom))
    else pure (.inr 0)

theorem smoothPlaneForward_sure {p cap n Θ D : ℕ} {K : Type} [Field K] [NumberField K] {F : IntermediateField ℚ K} [IsTotallyReal F]
    (θ : Basis (Fin n) ℚ F) (pow : IsPow2 (Θ : ℚ)) (quality : primePowerTowerQuality p cap ≤ Θ)
    (ans : AllowedAnswers SamplingAndCoins) (q : (WrittenImprovementSig n).Query)
    (dom : WrittenImprovementCalls (n*p) Θ D q) :
    (smoothPlaneForward pow quality q).Sure (ans.add (smoothPlaneCorrect θ))
      ((ans.add (smoothPlaneAllowed (p := p) (cap := cap) θ pow)) q) := by
  cases q with
  | inl r => exact Alg.Sure.ask fun _ h => h
  | inr r =>
    classical
    change (if pr : WrittenImprovementPlaneInput (n*p) Θ r then
      (Alg.ask (S := SamplingAndCoins ⊞ smoothPlaneSig p cap n) (.inr (rebuiltPlaneQuery r pow quality pr)))
      else pure (Sum.inr (0 : Fin n → ℚ) : WrittenPlaneReply n)).Sure _ _
    rw [dite_eq_left (show WrittenImprovementPlaneInput (n*p) Θ r from dom)]
    exact Alg.Sure.ask fun _ valid => valid

/-- Substituting this forwarding program preserves the written
correctness certificate and returns a plane reply. -/
theorem smoothPlaneAnswer_sure {p cap n m Θ D : ℕ} {K : Type} [Field K] [NumberField K] {F : IntermediateField ℚ K} [IsTotallyReal F]
    (θ : Basis (Fin n) ℚ F) (pow : IsPow2 (Θ : ℚ)) (quality : primePowerTowerQuality p cap ≤ Θ)
    (ans : AllowedAnswers SamplingAndCoins) {R : WrittenPlaneReply m → Prop}
    (run : Alg (WrittenImprovementSig n) (Option (WrittenPlaneReply m)))
    (cert : run.Abides (ans.add (smoothPlaneAllowed (p := p) (cap := cap) θ pow)) (WrittenImprovementCalls (n*p) Θ D)
      (fun o => ∃ a, o = some a ∧ R a)) :
    (((run.subst (smoothPlaneForward pow quality)).bind fun o => pure (o.getD (.inr 0)))).Sure
      (ans.add (smoothPlaneCorrect θ)) R := by
  have sound := cert.sure.subst_asked (h := smoothPlaneForward pow quality) fun r reach =>
    smoothPlaneForward_sure θ pow quality ans r (cert.asks r reach)
  refine sound.bind ?_
  intro o h
  obtain ⟨a,rfl,valid⟩ := h
  exact Alg.Sure.pure valid

end PrimeFiltration
