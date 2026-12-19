import SubexponentialFiltration.ShearTrial
import PrimeFiltration.SmoothTotientImprovementTrialCost

namespace SubexponentialFiltration

open QL QL.P01 QL.Descent Matrix Module NumberField PrimeFiltration OneField
open scoped MatrixOrder

abbrev WrittenAscentForm (n r : ℕ) :=
  WrittenCovariance (n := n) (r := r) × WrittenCovariance (n := n) (r := r) × ℚ

/-- Exact rational output in the original tensor coordinates. Here `s`
bounds the old majorizer on flags and `b` bounds the two new rank-one
contributions before multiplication by the child-plane quality. -/
def independentMajorant {n r : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (R a s b : ℚ) (q G : WrittenCovariance (n := n) (r := r))
    (χ : Fin r → Fin n → ℚ) (S : WrittenImprovementSample n r)
    (H : WrittenCovariance (n := n) (r := 2)) : WrittenAscentForm n r :=
  (q + writtenPlanePullback T H S.1 χ,
    (3 : ℚ) • G + (3*a*R) • writtenPeriodSquare T S.2.1 +
      (3*a/R) • writtenPeriodSquare T χ, 3*s + 3*a*b)

/-- A single ascent attempt. The transverse test is done before the child
call. The attempt succeeds only with an exactly verified integral form. -/
noncomputable def independentAscentTrial {n r k D : ℕ} (m : ℕ)
    (R X A s b : ℚ) (T : Fin n → Fin n → Fin n → ℚ) (one : Fin n → ℚ)
    (Z : Fin D → Fin r → Fin n → ℚ)
    (L : Fin k → Fin k → Fin r → ℚ) (cap : WrittenCovariance (n := n) (r := k))
    (q G : WrittenCovariance (n := n) (r := r)) (χ : Fin r → Fin n → ℚ) :
    Alg (WrittenImprovementSig n) (Option (WrittenAscentForm n r)) := by
  classical
  exact ((independentShearDraw m R T one Z q G χ).inl.bind fun S =>
    Alg.step [] (if periodRoundingAccept T L cap 0 S.2.1 then some S else none)).andThen fun S => do
      let w ← Alg.step [] (R, S.2.2, X)
      let answer : WrittenPlaneReply n ← Alg.ask (S := WrittenImprovementSig n) (Sum.inr w)
      Alg.step [] (answer.elim
        (fun H => if tablePlaneFormAccept T one A w H
          then some (independentMajorant T R (3/2*A*X) s b q G χ S H) else none)
        (fun _ => none))

section Feasibility

variable {Γ : Ctx} {n r k D m : Γ.ι → ℕ} {R X A s b : Γ.ι → ℚ}
  {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
  {one : ∀ i, Fin (n i) → ℚ} {Z : ∀ i, Fin (D i) → Fin (r i) → Fin (n i) → ℚ}
  {L : ∀ i, Fin (k i) → Fin (k i) → Fin (r i) → ℚ}
  {cap : ∀ i, WrittenCovariance (n := n i) (r := k i)}
  {q G : ∀ i, WrittenCovariance (n := n i) (r := r i)}
  {χ : ∀ i, Fin (r i) → Fin (n i) → ℚ}
  {S : ∀ i, WrittenImprovementSample (n i) (r i)}
  {H : ∀ i, WrittenCovariance (n := n i) (r := 2)}

theorem independentMajorant_poly
    (hn : PolyU Γ n) (hr : PolyU Γ r) (hT : Poly Γ T)
    (hR : Poly Γ R) (ha : Poly Γ A) (hs : Poly Γ s) (hb : Poly Γ b)
    (hq : Poly Γ q) (hG : Poly Γ G) (hχ : Poly Γ χ) (hS : Poly Γ S) (hH : Poly Γ H) :
    Poly Γ fun i => independentMajorant (T i) (R i) (A i) (s i) (b i) (q i) (G i) (χ i) (S i) (H i) := by
  have a3 := (Poly.const (3 : ℚ)).rat_mul ha
  have hF := periodWrittenFormAdd_poly hn hr hq (writtenPlanePullback_poly hn hr hT hH hS.fst hχ)
  have hG₁ := periodRationalFormScale_poly hn hr hG (Poly.const 3)
  have hG₂ := periodRationalFormScale_poly hn hr (writtenPeriodSquare_poly hr hT hS.snd.fst) (a3.rat_mul hR)
  have hG₃ := periodRationalFormScale_poly hn hr (writtenPeriodSquare_poly hr hT hχ) (a3.rat_div hR)
  exact hF.mk ((periodWrittenFormAdd_poly hn hr (periodWrittenFormAdd_poly hn hr hG₁ hG₂) hG₃).mk
    (((Poly.const (3 : ℚ)).rat_mul hs).rat_add (a3.rat_mul hb)))

/-- A fixed polynomial answer allowance can use the field data as well as
the variable portion of the shear request. -/
def sizedPlaneAnswers (n power room : ℕ) : AllowedAnswers (writtenPlaneSig n) :=
  fun q => {a | leafCount a ≤ (room+1+leafCount q)^power}

private theorem independentPlaneAsk_feas {Δ : Ctx} {ν : Δ.ι → ℕ} (cs power : ℕ) {room : Δ.ι → ℕ} (space : PBd Δ room)
    {w : ∀ i, WrittenShearQuery (ν i)} (hw : Poly Δ w) :
    Feas Δ (fun i => (baseAns cs).add (sizedPlaneAnswers (ν i) power (room i))) fun i =>
      Alg.ask (S := WrittenImprovementSig (ν i)) (Sum.inr (w i)) := by
  apply Feas.ask ((PolyT.const _).cons hw)
  exact Small.of_le (((space.add (.const 1)).add hw.leafCount).pow power) fun _ _ h => h

set_option maxHeartbeats 1300000 in
theorem independentAscentTrial_feas (cs power : ℕ) {room : Γ.ι → ℕ} (space : PBd Γ room)
    (hn : PolyU Γ n) (hr : PolyU Γ r) (hk : PolyU Γ k) (hD : PolyU Γ D) (hm : Poly Γ m)
    (hR : Poly Γ R) (hX : Poly Γ X) (hA : Poly Γ A) (hs : Poly Γ s) (hb : Poly Γ b)
    (hT : Poly Γ T) (ho : Poly Γ one) (hZ : Poly Γ Z) (hL : Poly Γ L) (hcap : Poly Γ cap)
    (hq : Poly Γ q) (hG : Poly Γ G) (hχ : Poly Γ χ) :
    Feas Γ (fun i => (baseAns cs).add (sizedPlaneAnswers (n i) power (room i))) fun i =>
      independentAscentTrial (m i) (R i) (X i) (A i) (s i) (b i) (T i) (one i) (Z i)
        (L i) (cap i) (q i) (G i) (χ i) := by
  classical
  unfold independentAscentTrial
  refine (Feas.bind (Feas.inl (independentShearDraw_feas cs hm hn hr hD hT ho hZ hq hG hχ hR)) ?_).andThen ?_
  · apply Feas.step []
    exact Poly.ite' (periodRoundingAccept_poly hn.weaken hr.weaken hk.weaken
      hT.weaken hL.weaken hcap.weaken
      (Poly.lam (PolyEnum.fin hr.weaken) (Poly.lam (PolyEnum.fin hn.weaken.weaken) (Poly.const (0 : ℚ))))
      Poly.var.snd.fst) Poly.var.some Poly.none
  · apply Feas.bind (Feas.step [] (hR.weaken.mk (Poly.var.snd.snd.mk hX.weaken)))
    apply Feas.bind (independentPlaneAsk_feas cs power space.weaken.weaken Poly.var)
    apply Feas.step []
    apply Poly.sumCases Poly.var
    · apply Poly.ite'
      · exact tablePlaneFormAccept_poly hn.weaken.weaken.weaken.weaken hT.weaken.weaken.weaken.weaken
          ho.weaken.weaken.weaken.weaken hA.weaken.weaken.weaken.weaken Poly.var.weaken.weaken Poly.var
      · have ha := ((Poly.const (3/2 : ℚ)).rat_mul hA).rat_mul hX
        exact (independentMajorant_poly hn.weaken.weaken.weaken.weaken hr.weaken.weaken.weaken.weaken
          hT.weaken.weaken.weaken.weaken hR.weaken.weaken.weaken.weaken ha.weaken.weaken.weaken.weaken
          hs.weaken.weaken.weaken.weaken hb.weaken.weaken.weaken.weaken hq.weaken.weaken.weaken.weaken
          hG.weaken.weaken.weaken.weaken hχ.weaken.weaken.weaken.weaken
          Poly.var.weaken.weaken.weaken Poly.var).some
      · exact Poly.none
    · exact Poly.none

end Feasibility

end SubexponentialFiltration
