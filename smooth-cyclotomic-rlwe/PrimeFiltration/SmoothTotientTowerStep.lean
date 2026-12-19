import PrimeFiltration.SmoothTotientTowerInput
import PrimeFiltration.SmoothTotientTowerChildReply

namespace PrimeFiltration

open QL QL.P01 QL.RankTwo QL.Boot QL.Approx Matrix Module NumberField OneField

variable {p cap n m : ℕ} [NeZero p] [NeZero m] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F L : IntermediateField ℚ K}
    [IsTotallyReal F] [IsTotallyReal L] {α : Basis (Fin (n+1)) ℚ F}
    [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]

/-- Restrict a written query to the child field, run the child scheduler,
and decode its terminal certificate into the parent-plane reply. -/
noncomputable def smoothTowerStep
    (T : Fin m → Fin m → Fin m → ℚ) (V : Fin (n+1) → Fin (n+1) → Fin (n+1) → ℚ)
    (E : Matrix (Fin m) (Fin (n+1)) ℚ) {e : ℕ} (D₀ : Matrix (Fin e) (Fin (n+1)) ℚ)
    (one : Fin m → ℚ) (oneChild : Fin (n+1) → ℚ)
    (Θ : ℕ) (t : Fin m → ℚ) (quality : ℚ) :
    Alg (WrittenImprovementSig (n+1)) (Option (WrittenPlaneReply m)) := by
  classical
  let out := smoothTowerInput T V E one oneChild Θ t
  let x := out.2.2.2
  exact if size : ParOk (primePowerCalibration cap p (n+1), 2*out.1, 1) then
    if valid : ∃ U : LatData F (Fin (2*out.1)), IsEncodingOf α x U.lat then
      smoothTowerChildReply size valid.choose x valid.choose_spec D₀ oneChild T V E
        ((Θ^4 : ℕ) : ℚ) out.2.1 out.2.2.1 quality
    else pure none
  else pure none

set_option maxHeartbeats 4200000 in
theorem smoothTowerStep_abides {β : Basis (Fin m) ℚ L}
    {T : Fin m → Fin m → Fin m → ℚ} {V : Fin (n+1) → Fin (n+1) → Fin (n+1) → ℚ}
    {E : Matrix (Fin m) (Fin (n+1)) ℚ}
    (hz : IsPrimitiveRoot ζ p) (hp : 2 < p) (incl : F ≤ L)
    (BA : Basis (Fin (n+1)) ℤ (𝓞 F)) (bA : ∀ i, (BA i : F) = α i)
    (BB : Basis (Fin m) ℤ (𝓞 L)) (bB : ∀ i, (BB i : L) = β i)
    (short : ∀ (v : Place F) j, |v (α j)| ≤ (p : ℝ)) (degree : n+1 ≤ p)
    (bounded : ∀ j (w : Place L), |w (β j)| ≤ (p : ℝ))
    (D₀ : Matrix (Fin (hz.powerBasis ℚ).dim) (Fin (n+1)) ℚ)
    (cols : ∀ i, D₀.col i = (hz.powerBasis ℚ).basis.equivFun ((BA i : F) : K))
    (one : Fin m → ℚ) (hOne : β.equivFun.symm one = 1)
    (oneChild : Fin (n+1) → ℚ) (hChild : α.equivFun.symm oneChild = 1)
    (hT : IsMultiplicationTable β T) (hV : IsMultiplicationTable α V)
    (hE : ∀ i j, E i j = β.repr (IntermediateField.inclusion incl (α j)) i)
    (v₀ : Place F) (Θ : ℕ) (pol : IsPow2 (Θ : ℚ)) (t : Fin m → ℚ) :
    letI : Algebra F L := (IntermediateField.inclusion incl).toRingHom.toAlgebra
    let out := smoothTowerInput T V E one oneChild Θ t
    ∀ (size : ParOk (primePowerCalibration cap p (n+1), 2*out.1, 1)),
    finrank F L ≤ cap →
    let θ := primePowerCallTheta cap p (n+1) (2*out.1) 1
    ∀ {quality : ℚ}, 1 ≤ quality → quality ≤ θ →
    ∀ (laws : Laws (writtenPlaneSig (n+1))) (failure : ℝ),
    (∀ s, ∀ μ ∈ laws (writtenImprovementPlaneQuery θ s),
      μ.prob {reply | ¬WrittenPlaneReply.Correct α θ (primePowerCallTheta_pow size) quality s reply} ≤ failure) →
    failure ≤ 1/32 → ∀ answers : AllowedAnswers (WrittenImprovementSig (n+1)),
    (smoothTowerStep (α := α) (p := p) (cap := cap) T V E D₀ one oneChild Θ t quality).Abides answers
      (WrittenImprovementCalls ((n+1)*p) θ (periodSchedulerSamplingRank (n+1) (2*out.1) (setting size).D))
      (fun o => ∃ reply, o = some reply ∧ WrittenPlaneReply.Correct β Θ pol (primePowerTowerQuality p cap : ℚ) t reply) := by
  classical
  intro out size step θ quality lo hi laws failure plane accurate answers
  let : Algebra F L := (IntermediateField.inclusion incl).toRingHom.toAlgebra
  obtain ⟨rank, b, sel, inj, U, carrier, enc⟩ :=
    smoothTowerInput_spec incl hT hV hE BA bA BB bB one hOne oneChild hChild Θ pol t
  have valid : ∃ U : LatData F (Fin (2*out.1)), IsEncodingOf α out.2.2.2 U.lat := ⟨U, enc⟩
  have same : valid.choose.lat = U.lat := HermitianLattice.ext
    (Submodule.ext fun y => (valid.choose_spec.2.1 y).trans (enc.2.1 y).symm)
    (Metric.ext (funext fun w => (valid.choose_spec.2.2 w).trans (enc.2.2 w).symm))
  unfold smoothTowerStep
  rw [dite_eq_left (show ParOk (primePowerCalibration cap p (n+1),
    2*(smoothTowerInput T V E one oneChild Θ t).1, 1) from size)]
  rw [dite_eq_left (show ∃ U : LatData F (Fin (2*(smoothTowerInput T V E one oneChild Θ t).1)),
    IsEncodingOf α (smoothTowerInput T V E one oneChild Θ t).2.2.2 U.lat from valid)]
  exact smoothTowerChildReply_abides size hz hp incl BA bA BB bB short degree bounded D₀ cols oneChild hChild
    hT hV hE v₀ Θ pol t out.2.1 out.2.2.2 (rank.trans_le step) out.2.2.1 inj valid.choose
    valid.choose_spec lo hi laws failure plane accurate answers b sel (same.trans carrier)

end PrimeFiltration
