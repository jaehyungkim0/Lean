import SubexponentialFiltration.AscentSpec

namespace SubexponentialFiltration

open QL QL.P01 Matrix Module NumberField PrimeFiltration OneField
open scoped ENNReal

private theorem prob_bind_assoc {S : Interface} {α β γ : Type} {L : Laws S}
    (t : Alg S α) (f : α → Alg S β) (g : β → Alg S γ) (P : γ → Prop) :
    ((t.bind f).bind g).prob L P = (t.bind fun x => (f x).bind g).prob L P := rfl

set_option maxHeartbeats 1500000 in
/-- Failure probability of the written ascent attempt. The child guarantee
is required only on planes below the cutoff. The caller can implement a
bounded child solver with arbitrary answers on all other requests. -/
theorem independentAscentTrial_failure {n r k D : ℕ} (m R : ℕ)
    {K : Type} [Field K] [NumberField K] {F : IntermediateField ℚ K} [IsTotallyReal F]
    {θ : Basis (Fin n) ℚ F} {T : Fin n → Fin n → Fin n → ℚ} (hT : IsMultiplicationTable θ T)
    (one : Fin n → ℚ) (hOne : θ.equivFun.symm one = 1)
    (B : Basis (Fin n) ℤ (𝓞 F)) (hB : ∀ i, (B i : F) = θ i)
    (Z : Fin D → Fin r → Fin n → ℚ) (L : Fin k → Fin k → Fin r → ℚ)
    (cap : WrittenCovariance (n := n) (r := k))
    (q G : WrittenCovariance (n := n) (r := r)) (χ : Fin r → Fin n → ℚ)
    (X A s b : ℚ) (aspect : IsPow2 (R : ℚ)) (cutoff : IsPow2 X) (Xone : 1 ≤ X)
    (laws : Laws (writtenPlaneSig n)) (ε : ℝ≥0∞) (δ : ℝ) :
    let request (S : WrittenImprovementSample n r) : WrittenShearQuery n := (R,S.2.2,X)
    let plane (S : WrittenImprovementSample n r) := decodeShear θ (request S) ⟨aspect,cutoff,Xone⟩
    let bad (S : WrittenImprovementSample n r) :=
      (¬ periodRoundingAccept T L cap 0 S.2.1) ∨ ∃ Y, (plane S).IsLine Y
    (independentShearDraw m (R : ℚ) T one Z q G χ).prob gauss bad ≤ ε →
    (∀ S, (¬ ∃ Y, (plane S).IsLine Y) →
      ∀ μ ∈ laws (request S), μ.prob {answer | ¬ answer.elim
        (fun H => (plane S).IsForm A (H.map θ.equivFun.symm)) (fun _ => False)} ≤ δ) →
    (independentAscentTrial m (R : ℚ) X A s b T one Z L cap q G χ).prob
      (gauss.add laws) (· = none) ≤ ε + .ofReal δ := by
  classical
  intro request plane bad draw child
  unfold independentAscentTrial Alg.andThen
  rw [prob_bind_assoc]
  apply Alg.prob_bind_le (P := bad) ((Alg.prob_inl (L := gauss) (L' := laws)).trans_le draw)
  intro S _ safe
  have pass : periodRoundingAccept T L cap 0 S.2.1 := by
    by_contra no
    exact safe (Or.inl no)
  have noLine : ¬ ∃ Y, (plane S).IsLine Y := fun badLine => safe (Or.inr badLine)
  rw [ite_eq_left pass]
  change (Alg.ask (S := WrittenImprovementSig n) (.inr (request S))).prob (gauss.add laws)
    (fun answer : WrittenPlaneReply n => answer.elim
      (fun H => if tablePlaneFormAccept T one A (request S) H
          then some (independentMajorant T R (3/2*A*X) s b q G χ S H) else none)
      (fun _ => none) = none) ≤ .ofReal δ
  apply Alg.prob_ask_le
  intro μ hm
  refine (PMF.pr_mono _ ?_).trans (child S noLine μ hm)
  rintro (H | z) fails
  · intro correct
    have test := (planeFormAccept_iff hT one hOne B hB A (request S) ⟨aspect,cutoff,Xone⟩ H).2 correct
    simp [test] at fails
  · exact fun h => h

end SubexponentialFiltration
