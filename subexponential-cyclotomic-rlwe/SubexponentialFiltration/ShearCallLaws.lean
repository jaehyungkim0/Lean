import SubexponentialFiltration.PlaneCalls
import QL.Text.Alg.Law.Among

namespace SubexponentialFiltration

open QL QL.P01 PrimeFiltration OneField NumberField
open scoped ENNReal

/-- The same exact answer conversion is used by the query substitution
and the probability law on shear answers. -/
def shearReply {n : ℕ} (x : Option (WrittenPlaneForm n)) : WrittenPlaneReply n :=
  x.elim (.inl 0) Sum.inl

def shearCallLaws {n : ℕ} (T : Fin n → Fin n → Fin n → ℚ) (one : Fin n → ℚ)
    (L : Laws (generalPlaneSig n)) : Laws (writtenPlaneSig n) :=
  fun q => (PMF.map shearReply) '' L (tableWrittenFreePlane T one q,q.2.2)

theorem liftShearCall_among {n : ℕ} (T : Fin n → Fin n → Fin n → ℚ) (one : Fin n → ℚ)
    (L : Laws (generalPlaneSig n)) (q : (WrittenImprovementSig n).Query) :
    (liftShearCall T one q).Among (gauss.add L) ((gauss.add (shearCallLaws T one L)) q) := by
  cases q with
  | inl q =>
    intro f
    change 0+(⨆ μ ∈ gauss q, ∑' a, μ a * f a) ≤ _
    rw [zero_add]
    rfl
  | inr w =>
    let req := (tableWrittenFreePlane T one w,w.2.2)
    have ask : (Alg.ask (S := PlaneBodySig n) (Sum.inr req)).Among
        (gauss.add L) (L req) := by
      intro f
      change 0+(⨆ μ ∈ L req, ∑' a, μ a * f a) ≤ _
      rw [zero_add]
      exact le_rfl
    have h := ask.map (shearReply (n := n))
    intro f
    change ((Alg.ask (S := PlaneBodySig n) (.inr req)).bind fun a =>
      Alg.step [] (shearReply a)).wp ((gauss.add L).fn 0) 0 f ≤ _
    rw [Alg.wp_bind]
    exact h f

theorem liftShearCall_failure {n : ℕ} {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    (θ : Module.Basis (Fin n) ℚ F) (T : Fin n → Fin n → Fin n → ℚ) (one : Fin n → ℚ)
    (L : Laws (generalPlaneSig n)) (A : ℚ) (w : WrittenShearQuery n) (hw : ValidShear w) {ε : ℝ}
    (good : ∀ μ ∈ L (tableWrittenFreePlane T one w,w.2.2),
      μ.prob {a | ¬ ∃ H ∈ a, (decodeShear θ w hw).IsForm A (H.map θ.equivFun.symm)} ≤ ε) :
    ∀ μ ∈ shearCallLaws T one L w,
      μ.prob {answer | ¬ answer.elim (fun H => (decodeShear θ w hw).IsForm A (H.map θ.equivFun.symm))
        (fun _ => False)} ≤ ε := by
  rintro μ ⟨ν, mem, rfl⟩
  rw [PMF.pr_map]
  refine (PMF.pr_mono _ ?_).trans (good ν mem)
  rintro (_ | H) h ⟨G, mem, g⟩
  · simp at mem
  · have h₀ : H = G := by simpa using mem
    subst G
    exact h g

end SubexponentialFiltration
