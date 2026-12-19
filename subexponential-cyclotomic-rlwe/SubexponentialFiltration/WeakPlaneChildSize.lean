import SubexponentialFiltration.PlaneChildAsks
import SubexponentialFiltration.WeakPlaneStage
import SubexponentialFiltration.BinaryScaleCost
import SubexponentialFiltration.StageCalibrationCost

namespace SubexponentialFiltration

open QL QL.P01 PrimeFiltration OneField Matrix

/-- Only the unchanged parent or a free plane on the bounded grid
can be passed to the next lower approximation level. -/
def WeakPlaneChild {n : ℕ} (m J A : ℕ) (T : Fin n → Fin n → Fin n → ℚ) (one : Fin n → ℚ)
    (parent q : GeneralPlaneRequest n) : Prop :=
  q = parent ∨ ∃ w, BinaryShearInputs m J A w ∧ q = (tableWrittenFreePlane T one w,w.2.2)

theorem weakPlaneStage_childAsks [Part3.Apps] [Pow2Rule] {n N m J A R : ℕ} [NeZero m]
    (hA : 0 < A) (nextA : ℚ) (D₀ : Matrix (Fin N) (Fin (n+1)) ℚ)
    (T : Fin (n+1) → Fin (n+1) → Fin (n+1) → ℚ) (one : Fin (n+1) → ℚ)
    (q : GeneralPlaneRequest (n+1)) (ans : AllowedAnswers (PlaneBodySig (n+1))) :
    (weakPlaneStage m J A R nextA D₀ T one q).Asks ans
      (Sum.elim (fun _ => True) (WeakPlaneChild m J A T one q)) := by
  let ok := Sum.elim (fun _ : SamplingAndCoins.Query => True) (WeakPlaneChild m J A T one q)
  let start := (Alg.ask (S := PlaneBodySig (n+1)) (.inr q)).bind
    (guardGeneralForm T q.1 A q.2)
  have init : start.Asks ans ok :=
    (Alg.Asks.ask (show ok (.inr q) from .inl rfl)).bind (fun _ _ => .step)
  unfold weakPlaneStage
  apply Alg.Asks.andThen init.tries
  intro H _
  apply Alg.Asks.bind
  · let seed := writtenPlaneSeed q.1 H (2*A*q.2)
    have body := binaryImprove_shearAsks (m := m) (J := J) (R := R) (c := 18) (attempts := binaryAttempts J)
      hA D₀ T one q.1 q.2 seed ⊤
    refine Alg.Asks.subst (fun _ _ _ => trivial) body ?_
    intro call hc
    cases call with
    | inl l => exact Alg.Asks.ask trivial
    | inr w =>
      exact (Alg.Asks.ask (show ok (.inr (tableWrittenFreePlane T one w,w.2.2)) from
        .inr ⟨w,hc,rfl⟩)).bind (fun _ _ => .step)
  · exact fun _ _ => .step

theorem binaryShearInputs_small {Γ : Ctx} {n m J A : Γ.ι → ℕ}
    (hn : PolyU Γ n) (hm : Poly Γ m) (hJ : Poly Γ J) (hA : Poly Γ A) :
    Small Γ (fun i => WrittenShearQuery (n i)) (fun i w => BinaryShearInputs (m i) (J i) (A i) w) := by
  let Δ := Γ.ext (fun _ => ℕ) (fun i j => 2 ≤ j ∧ j ≤ J i)
  let asp (i : Δ.ι) := A i.1*binaryAspectMultiplier (2*i.2.1)
  have j : Poly Δ (fun i => i.2.1) := Poly.var
  have ha : Poly Δ asp := hA.weaken.nat_mul (binaryAspectMultiplier_poly ((QL.Poly.const 2).nat_mul j))
  have hx := (stageChildCutoff_poly hm hn.toPoly).rat_natCast.weaken (P := fun i j => 2 ≤ j ∧ j ≤ J i)
  have vec := shearGrid_small hn.weaken (hn.toPoly.weaken.nat_mul hm.weaken) ha
  have small : Small Δ (fun i => WrittenShearQuery (n i.1)) (fun i w =>
      SmallShearQuery (n i.1*m i.1) (asp i) (stageChildCutoff (m i.1) (n i.1)) w) :=
    (ha.rat_natCast.small.prod (vec.prod hx.small)).mono (fun _ _ h => ⟨h.1,h.2.2,h.2.1⟩)
  have index : Small Γ (fun _ => ℕ) (fun i j => 2 ≤ j ∧ j ≤ J i) :=
    (Small.nat_le hJ).mono (fun _ _ h => h.2)
  exact (index.bind small).mono (fun i w ⟨j,lo,hi,h⟩ => ⟨j,⟨lo,hi⟩,h⟩)

theorem freePlaneChild_small {Γ : Ctx} {n m J A : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ} {one : ∀ i, Fin (n i) → ℚ}
    (hn : PolyU Γ n) (hm : Poly Γ m) (hJ : Poly Γ J) (hA : Poly Γ A) (hT : Poly Γ T) (ho : Poly Γ one) :
    Small Γ (fun i => GeneralPlaneRequest (n i)) (fun i q => ∃ w, BinaryShearInputs (m i) (J i) (A i) w ∧
      q = (tableWrittenFreePlane (T i) (one i) w,w.2.2)) := by
  let Δ := Γ.ext (fun i => WrittenShearQuery (n i)) (fun i w => BinaryShearInputs (m i) (J i) (A i) w)
  let w (i : Δ.ι) := i.2.1
  have hw : Poly Δ w := Poly.var
  have q := (tableWrittenFreePlane_poly hn.weaken hT.weaken ho.weaken hw).mk hw.snd.snd
  exact ((binaryShearInputs_small hn hm hJ hA).bind
    (β := fun i => GeneralPlaneRequest (n i)) q.small).mono (fun _ _ ⟨w,h,eq⟩ => ⟨w,h,eq⟩)

end SubexponentialFiltration
