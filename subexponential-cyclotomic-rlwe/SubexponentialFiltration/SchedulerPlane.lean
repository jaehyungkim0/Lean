import SubexponentialFiltration.SchedulerCalibration
import SubexponentialFiltration.PlaneEncoding
import PrimeFiltration.SmoothTotientFiltrationForward

namespace SubexponentialFiltration

open QL QL.P01 QL.RankTwo QL.Boot Module NumberField PrimeFiltration OneField

/-- A certified form with a stronger quality bound also meets the
scheduler's requested quality. Line replies use the same strict cutoff. -/
theorem schedulerPlaneCorrect_of_quality {n Θ : ℕ} {K : Type} [Field K] [NumberField K]
    {F : IntermediateField ℚ K} [IsTotallyReal F] (θ : Basis (Fin n) ℚ F)
    (pol : IsPow2 (Θ : ℚ)) (t : Fin n → ℚ) {a b : ℚ} (le : a ≤ b)
    (answer : WrittenPlaneReply n)
    (correct : WrittenPlaneReply.Correct θ Θ pol a t answer) :
    WrittenPlaneReply.Correct θ Θ pol b t answer := by
  let Q := writtenImprovementPlaneRead θ Θ pol t
  cases answer with
  | inl H =>
    change Q.IsForm a (H.map θ.equivFun.symm) at correct
    change Q.IsForm b (H.map θ.equivFun.symm)
    exact ⟨correct.integral, correct.lower, correct.upper.trans
      ((totPos_gram Q.r_pos Q.t).smul_mono
        (mul_le_mul_of_nonneg_right le (zero_le_one.trans Q.one_le_x)))⟩
  | inr z => exact correct

/-- Send the bounded solver's explicit failure to an always available
written reply. The scheduler tests its replies and has a separate law
for the probability of an incorrect reply. -/
def schedulerPlaneOutput {n : ℕ} (answer : Option (WrittenPlaneReply n)) : WrittenPlaneReply n :=
  answer.getD (.inl 0)

theorem schedulerPlaneOutput_prob {n Θ : ℕ} {K : Type} [Field K] [NumberField K]
    {F : IntermediateField ℚ K} [IsTotallyReal F] (θ : Basis (Fin n) ℚ F)
    (pol : IsPow2 (Θ : ℚ)) (t : Fin n → ℚ) {a b : ℚ} (le : a ≤ b)
    (μ : PMF (Option (WrittenPlaneReply n))) :
    (μ.map schedulerPlaneOutput).prob {out | ¬WrittenPlaneReply.Correct θ Θ pol b t out} ≤
      μ.prob {o | ∀ out ∈ o, ¬WrittenPlaneReply.Correct θ Θ pol a t out} := by
  rw [PMF.pr_map]
  apply PMF.pr_mono
  intro o ho out mem passed
  obtain rfl : o = some out := by simpa using mem
  exact ho (schedulerPlaneCorrect_of_quality θ pol t le out passed)

theorem schedulerPlaneOutput_poly {Γ : Ctx} {n : Γ.ι → ℕ}
    {out : ∀ i, Option (WrittenPlaneReply (n i))} (hn : PolyU Γ n) (hOut : Poly Γ out) :
    Poly Γ (fun i => schedulerPlaneOutput (out i)) := by
  let two := Poly.un_const (Γ := Γ) 2
  have zero : Poly Γ (fun i => fun (_ _ : Fin 2) (_ : Fin (n i)) => (0 : ℚ)) :=
    Poly.lam (PolyEnum.fin two) (Poly.lam (PolyEnum.fin two.weaken)
      (Poly.lam (PolyEnum.fin hn.weaken.weaken) (QL.Poly.const (0 : ℚ))))
  have z : QL.Poly Γ (fun i => (Sum.inl 0 : WrittenPlaneReply (n i))) := zero.inl
  have h := hOut.optionCases (b := fun i => (Sum.inl 0 : WrittenPlaneReply (n i))) (f := fun _ a => a)
    (z.le Ctx.Le.refl.sub) QL.Poly.var
  exact h.congr fun i => by cases out i <;> rfl

/-- The semantic interface between an optional dyadic plane solver and
the exact written filtration scheduler. Any family of laws for the
solver's replies passes through the same encoded default operation. -/
theorem calibratedPlaneLaw {n p Θ e : ℕ} {K : Type} [Field K] [NumberField K]
    {F : IntermediateField ℚ K} [IsTotallyReal F]
    (hp : 0 < p) (θ : Basis (Fin n) ℚ F) (pol : IsPow2 (Θ : ℚ))
    (source : (w : WrittenShearQuery n) → Set (PMF (Option (WrittenPlaneReply n)))) {ε : ℝ}
    (guarantee : ∀ t, ∀ μ ∈ source (writtenImprovementPlaneQuery Θ t),
      μ.prob {o | ∀ out ∈ o, ¬WrittenPlaneReply.Correct θ Θ pol (p^e : ℕ) t out} ≤ ε) :
    let laws : Laws (writtenPlaneSig n) := fun w => (fun μ => μ.map schedulerPlaneOutput) '' source w
    ∀ t, ∀ μ ∈ laws (writtenImprovementPlaneQuery Θ t),
      μ.prob {o | ¬WrittenPlaneReply.Correct θ Θ pol (primePowerTowerQuality p (schedulerCap e p) : ℚ) t o} ≤ ε := by
  intro laws t μ hm
  obtain ⟨ν, hν, rfl⟩ := hm
  exact (schedulerPlaneOutput_prob θ pol t (by exact_mod_cast schedulerCallQuality_ge e p hp) ν).trans
    (guarantee t ν hν)

end SubexponentialFiltration
