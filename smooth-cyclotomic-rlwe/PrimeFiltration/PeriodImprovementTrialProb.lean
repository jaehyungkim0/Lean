import PrimeFiltration.PeriodImprovementTrial

namespace PrimeFiltration.OneField

open QL QL.P01 QL.Shape QL.Square QL.RankTwo Matrix NumberField Module
open scoped ENNReal

variable {n r u δ g j p Θ : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {E : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ E} {A : Fin n → Finset (ZMod p)} [IsTotallyReal E]
    [Part3.Apps] [Pow2Rule]

/-- The semantic accuracy event for an answer to the written plane query. -/
def WrittenPlaneReply.Correct (θ : Basis (Fin n) ℚ E) (Θ : ℕ)
    (pol : IsPow2 (Θ : ℚ)) (a₀ : ℚ) (t : Fin n → ℚ) (a : WrittenPlaneReply n) : Prop :=
  let plane := writtenImprovementPlaneRead θ Θ pol t
  a.elim (fun H => plane.IsForm a₀ (H.map θ.equivFun.symm))
    (fun z => plane.IsLine (Submodule.span E {![θ.equivFun.symm z, 1]}))

set_option maxHeartbeats 1400000 in
/-- An accepted draw and a correct plane reply suffice for progress.
The two oracle failure bounds add for the actual written trial. -/
theorem writtenImprovementTrial_prob (hz : IsPrimitiveRoot ζ p)
    (pres : IsPeriodPresentation ζ E θ A) (size : ∀ i, (A i).card = finrank E K)
    (realField : ∀ w : E →+* ℂ, ∃ v : E →+* ℝ, w = Complex.ofRealHom.comp v)
    (x : WrittenLattice n δ)
    (e : Fin r ≃ SST ((2*j) • ω δ g)) (f : Fin u ≃ SST (j • ω δ g))
    (q G : WrittenCovariance (n := n) (r := r)) (χ : Fin r → Fin n → ℚ)
    (s a₀ : ℚ) (pol : IsPow2 (Θ : ℚ))
    (X : Submodule ℤ (Fin r → Fin n → ℚ)) (laws : Laws (writtenPlaneSig n))
    (Bad : WrittenImprovementSample n r → Prop) (Good : WrittenImprovementTrialResult n r → Prop)
    (bnd : ℝ≥0∞) (failure : ℝ)
    (draw : (writtenImprovementDraw p Θ (writeCells A) x e f s q G χ).prob gauss
      (fun o => ∀ S ∈ o, Bad S) ≤ bnd)
    (plane : ∀ t, ∀ μ ∈ laws (writtenImprovementPlaneQuery Θ t),
      μ.prob {a | ¬WrittenPlaneReply.Correct θ Θ pol a₀ t a} ≤ failure)
    (progress : let T := periodMultiplicationTable p (fun a => (A a).image ZMod.val)
      ∀ S, ¬Bad S →
        (∀ H, WrittenPlaneReply.Correct θ Θ pol a₀ S.2.2 (.inl H) →
          Good (.inl (writtenImprovementMajorant T Θ a₀ s q G χ S H))) ∧
        (∀ z, WrittenPlaneReply.Correct θ Θ pol a₀ S.2.2 (.inr z) →
          Good (.inr (writtenImprovementCut T X S.1 χ z)))) :
    (writtenImprovementTrial p Θ (writeCells A) x e f a₀ s q G χ X).prob (gauss.add laws)
      (fun o => ∀ out ∈ o, ¬Good out) ≤ bnd + ENNReal.ofReal failure := by
  classical
  unfold writtenImprovementTrial Alg.andThen
  apply Alg.prob_bind_le (P := fun o => ∀ S ∈ o, Bad S) ((Alg.prob_inl (L := gauss) (L' := laws)).trans_le draw)
  rintro (_ | S) _ hBad
  · exact (hBad (by simp)).elim
  · have safe : ¬Bad S := fun h => hBad (by simpa using h)
    change (Alg.ask (S := WrittenImprovementSig n) (.inr (writtenImprovementPlaneQuery Θ S.2.2))).prob
      (gauss.add laws) (fun answer => ∀ out ∈ writtenImprovementReply p Θ (writeCells A) a₀ s q G χ X S answer,
        ¬Good out) ≤ ENNReal.ofReal failure
    apply Alg.prob_ask_le
    intro μ law
    refine (PMF.pr_mono _ ?_).trans (plane S.2.2 μ law)
    intro answer outBad correct
    change ∀ out ∈ writtenImprovementReply p Θ (writeCells A) a₀ s q G χ X S answer, ¬Good out at outBad
    unfold writtenImprovementReply at outBad
    rw [readPeriodCells_write] at outBad
    obtain ⟨formGood,lineGood⟩ := progress S safe
    cases answer with
    | inl H =>
      have test := (writtenPlaneFormAccept_iff hz pres size realField a₀ Θ pol S.2.2 H).2 correct
      dsimp only [Sum.elim_inl] at outBad
      rw [ite_eq_left test] at outBad
      exact outBad _ (by simp) (formGood H correct)
    | inr z =>
      have test := (writtenPlaneLineAccept_iff hz pres size Θ pol S.2.2 z).2 correct
      dsimp only [Sum.elim_inr] at outBad
      rw [ite_eq_left test] at outBad
      exact outBad _ (by simp) (lineGood z correct)

end PrimeFiltration.OneField
