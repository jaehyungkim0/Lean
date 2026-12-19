import PrimeFiltration.PeriodTowerForwardContract
import QL.Close.Vegas.Solves

namespace PrimeFiltration.OneField

open QL QL.P01 QL.Boot QL.Approx

set_option maxRecDepth 1200 in
theorem periodTowerForward_feas {Γ : Ctx} {p n Θ k D : Γ.ι → ℕ} (cs power : ℕ)
    (hp : Poly Γ p) (hn : PolyU Γ n) (ht : Poly Γ Θ)
    (pp : ∀ i, (p i).Prime) (odd : ∀ i, 2 < p i) (pos : ∀ i, 0 < n i)
    (dvd : ∀ i, n i ∣ (p i-1)/2)
    (pow : ∀ i, IsPow2 (Θ i : ℚ)) (quality : ∀ i, periodTowerQuality (p i) (periodTowerPrimeBound (p i)) ≤ Θ i)
    (depth : ∀ i, periodTowerDepth (n i) = k i)
    (size : ∀ q : PeriodTowerPlaneData, ∀ h : q.Valid, ∀ a : WrittenPlaneReply q.1,
      periodTowerDataCorrect q h a → writtenPlaneAnswers q.1 power q.query a) :
    Feas (Γ.query (fun i => WrittenImprovementSig (n i)) fun i => WrittenImprovementCalls (p i) (Θ i) (D i))
      (fun i => (baseAns cs).add (periodTowerCorrect (k i.1))) fun i =>
        periodTowerForward (p i.1) (Θ i.1) (k i.1) i.2.1 := by
  refine Feas.query_add (Γ := Γ) (S := fun _ => SamplingAndCoins) (S' := fun i => writtenPlaneSig (n i))
    (T := fun i => SamplingAndCoins ⊞ periodTowerSig (k i))
    (P := fun i => WrittenImprovementCalls (p i) (Θ i) (D i))
    (ans := fun i => (baseAns cs).add (periodTowerCorrect (k i)))
    (h := fun i => periodTowerForward (p i) (Θ i) (k i)) ?_ ?_
  · let Δ := Γ.query (fun _ => SamplingAndCoins) fun i q => WrittenImprovementCalls (n := n i) (p i) (Θ i) (D i) (.inl q)
    let q (i : Δ.ι) := i.2.1
    have hq : PolyT Δ fun i => InterfaceCode.q (q i) := Poly.query
    have h := exists_answers cs hq.2
    have small : Small Δ (fun i => SamplingAndCoins.Answer (q i)) fun i => baseAns cs (q i) := by
      obtain ⟨B,bB,hB⟩ := h
      exact Small.of_le bB fun i a ha => hB i (q i) le_rfl a ha
    have txt : Feas Δ (fun i => (baseAns cs).add (periodTowerCorrect (k i.1))) fun i =>
        Alg.ask (S := SamplingAndCoins ⊞ periodTowerSig (k i.1)) (Sum.inl (q i)) :=
      Feas.ask ((PolyT.const _).cons hq) small
    exact txt.congr fun i => (periodTowerForward_inl (q i)).symm
  · let Δ := Γ.query (fun i => writtenPlaneSig (n i))
        fun i q => WrittenImprovementCalls (p i) (Θ i) (D i) (.inr q)
    let q (i : Δ.ι) : WrittenShearQuery (n i.1) := i.2.1
    let w (i : Δ.ι) := periodTowerForwardData (p i.1) (Θ i.1) (q i)
    let valid (i : Δ.ι) := periodTowerForwardData_valid (pp i.1) (odd i.1) (pos i.1) (dvd i.1)
      (pow i.1) (quality i.1) i.2.2
    let r (i : Δ.ι) : PeriodTowerQuery (k i.1) := ⟨w i, valid i, depth i.1⟩
    have hq : Poly Δ q := Poly.var
    have hw : Poly Δ w := periodTowerForwardData_poly hp.weaken hn.weaken ht.weaken hq
    have small : Small Δ (fun i => WrittenPlaneReply (n i.1)) fun i a => periodTowerCorrect (k i.1) (r i) a := by
      apply Small.of_le (((PBd.const 1).add hq.leafCount).pow power)
      intro i a correct
      have h := size (w i) (valid i) a correct
      rw [periodTowerForwardData_query i.2.2] at h
      exact h
    have txt : Feas Δ (fun i => (baseAns cs).add (periodTowerCorrect (k i.1))) fun i =>
        Alg.ask (S := SamplingAndCoins ⊞ periodTowerSig (k i.1)) (Sum.inr (r i)) :=
      Feas.ask ((PolyT.const _).cons hw) small
    exact txt.congr fun i => (periodTowerForward_inr (q i) ⟨valid i,depth i.1⟩).symm

end PrimeFiltration.OneField
