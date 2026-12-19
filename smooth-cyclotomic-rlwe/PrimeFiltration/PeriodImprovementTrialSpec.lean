import PrimeFiltration.PeriodImprovementTrialRelation
import PrimeFiltration.PeriodImprovementCutTransport
import PrimeFiltration.PeriodImprovementLineSpec

namespace PrimeFiltration.OneField

open QL QL.P01 QL.Shape QL.Square QL.Descent Matrix NumberField Module

variable {n r u δ g j p Θ D : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {E : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ E} {A : Fin n → Finset (ZMod p)} [IsTotallyReal E]
    [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]

set_option maxHeartbeats 2600000 in
/-- Every result accepted by the actual written trial either improves the
majorant or gives an exact cut preserving every positive witness. -/
theorem writtenImprovementTrial_correct (hz : IsPrimitiveRoot ζ p)
    (pres : IsPeriodPresentation ζ E θ A) (size : ∀ i, (A i).card = finrank E K)
    (realField : ∀ w : E →+* ℂ, ∃ v : E →+* ℝ, w = Complex.ofRealHom.comp v)
    (x : WrittenLattice n δ) (U : LatData E (Fin δ)) (hx : IsEncodingOf θ x U.lat)
    (v₀ : Place E) (hg : g ∈ Set.Ioo 0 δ) (hj : 2 ≤ j) (bound : r*n ≤ D)
    (e : Fin r ≃ SST ((2*j) • ω δ g)) (f : Fin u ≃ SST (j • ω δ g))
    (q G : WrittenCovariance (n := n) (r := r)) (χ : Fin r → Fin n → ℚ)
    {s a₀ : ℚ} (hs : 0 < s) (ha₀ : 1 ≤ a₀) (haΘ : a₀ ≤ Θ)
    (pol : IsPow2 (Θ : ℚ)) (large : 264 ≤ Θ)
    (axisBudget : 2048*(p : ℝ)^2*(finrank ℚ E : ℝ)^2 ≤ 9*(Θ : ℝ))
    (tailBudget : let C := calculus U hg j
      2^(2*C.t)*Real.log (80*(finrank ℚ E : ℝ)*C.nZ)*
        (128*(p : ℝ)^2*(finrank ℚ E : ℝ)^2) ≤ Θ)
    (quadric : PeriodQuadricResult (calculus U hg j) Θ (periodQuadricLevel Θ s) (periodQuadricCenterScale Θ s)
      (fun i => θ.equivFun.symm (χ (e.symm i))) (decodeTableauForm θ e q) (decodeTableauForm θ e G))
    (X : Submodule ℤ (Fin r → Fin n → ℚ)) (answers : AllowedAnswers (WrittenImprovementSig n)) :
    let C := calculus U hg j
    let H := Metric.ofE _ (periodImprovementLinePositive (by omega : 0 < Θ) hs quadric)
    let trial := writtenImprovementTrial p Θ (writeCells A) x e f a₀ s q G χ X
    trial.Sure answers (fun o => ∀ out ∈ o, out.elim
      (fun out =>
        let val : MForm E (SST ((2*j) • ω δ g)) :=
          ⟨decodeTableauForm θ e out.1, decodeTableauForm θ e out.2.1, out.2.2⟩
        C.L.IsMajorized val ∧ 4*val.s ≤ s/(Θ : ℚ)^2)
      (fun Y =>
        let read := periodReadTableau θ e
        Y ≤ X ∧ ∀ y ∈ X.map read, y ≠ 0 → 0 < H.degree (C.L.line y).1 →
          y ∈ Y.map read ∧ C.Pure y ∧
            Real.log (periodQuadricMass Θ s : ℝ) < 2*C.L.metric.degree (C.L.line y).1)) := by
  classical
  intro C H trial o oOut out outMem
  have Θpos : 0 < Θ := by omega
  have valid := valid_calculus U hg j hj
  obtain ⟨S, SOut, reply, _, result⟩ := writtenImprovementTrial_out p Θ (writeCells A) x e f
    a₀ s q G χ X answers (outMem ▸ oOut)
  obtain ⟨draw, _⟩ := writtenImprovementDraw_spec hz pres size realField x U hx v₀
    hg hj bound e f q G χ hs Θpos axisBudget tailBudget quadric (fun a => answers (.inl a))
  obtain ⟨dual, eta, small, lo, hi⟩ := draw.sure _ SOut S (by simp)
  let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
  let w := writtenImprovementPlaneQuery Θ S.2.2
  let χ₀ := fun i => θ.equivFun.symm (χ (e.symm i))
  let ξ := fun i => θ.equivFun.symm (S.1 (e.symm i))
  let η := fun i => θ.equivFun.symm (S.2.1 (e.symm i))
  let P := periodShearBase p (decodeTableauForm θ e G)
  have lower : TotLe (((2/3 : ℚ) : E) • RankTwo.gram ((Θ : ℚ)^11) (ξ ⬝ᵥ axis P χ₀))
      (RankTwo.gram ((Θ : ℚ)^11) (θ.equivFun.symm S.2.2)) := by
    simpa only [Nat.cast_pow] using lo
  have upper : TotLe (RankTwo.gram ((Θ : ℚ)^11) (θ.equivFun.symm S.2.2))
      (((3/2 : ℚ) : E) • RankTwo.gram ((Θ : ℚ)^11) (ξ ⬝ᵥ axis P χ₀)) := by
    simpa only [Nat.cast_pow] using hi
  have small' : AbsLe (C.lift₀ η) (((((Θ : ℚ)*periodQuadricRoot Θ s) : ℚ) : E) • C.L'.T) := by
    rw [show η = circ P χ₀ ξ from eta]
    exact small
  unfold writtenImprovementReply at result
  rw [readPeriodCells_write] at result
  cases reply with
  | inl F =>
    change (if writtenPlaneFormAccept T a₀ w F then
      some (Sum.inl (writtenImprovementMajorant T Θ a₀ s q G χ S F)) else none) = some out at result
    split at result
    · rename_i test
      have eq := Option.some.inj result
      subst out
      exact writtenImprovementForm_spec hz pres size realField valid e pol large hs ha₀ haΘ q G χ S F quadric
        dual eta small' lower upper test
    · contradiction
  | inr z =>
    change (if writtenPlaneLineAccept T w z then
      some (Sum.inr (writtenImprovementCut T X S.1 χ z)) else none) = some out at result
    split at result
    · rename_i test
      have eq := Option.some.inj result
      subst out
      refine ⟨inf_le_left, ?_⟩
      intro y hy hy₀ positive
      let plane := writtenImprovementPlaneRead θ Θ pol S.2.2
      have hR : plane.r = (Θ : ℚ)^11 := by change ((Θ^11 : ℕ) : ℚ) = _; rw [Nat.cast_pow]
      have hX : plane.x = (Θ : ℚ)^4 := by change ((Θ^4 : ℕ) : ℚ) = _; rw [Nat.cast_pow]
      have near : TotLe (((2/3 : ℚ) : E) • RankTwo.gram ((Θ : ℚ)^11) (ξ ⬝ᵥ axis P χ₀)) plane.gram := by
        change TotLe _ (RankTwo.gram plane.r (θ.equivFun.symm S.2.2))
        rwa [hR]
      have ok := (writtenPlaneLineAccept_iff hz pres size Θ pol S.2.2 z).1 test
      obtain ⟨pure, deg, gone⟩ := periodImprovementLine_preserves (p := p) valid hs large quadric
        dual hy₀ positive small plane hR hX near (θ.equivFun.symm z) ok
      have cut := writtenImprovementCut_map hz pres size e X S.1 χ z
      refine ⟨?_, pure, deg⟩
      rw [cut]
      exact ⟨hy,gone⟩
    · contradiction

end PrimeFiltration.OneField
