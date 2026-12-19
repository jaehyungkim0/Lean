import PrimeFiltration.PeriodDyadicInitializedEvents
import PrimeFiltration.PeriodSchedulerSlackBound
import PrimeFiltration.PeriodDyadicModelFast
import PrimeFiltration.PeriodSchedulerThetaCost

namespace PrimeFiltration.OneField

open QL QL.P01 QL.Shape QL.Approx QL.Boot QL.Square RankOne Matrix Module NumberField Real

private theorem periodRoundingEventBound_bounded {Γ : Ctx} {m : Γ.ι → ℕ} (hm : PBd Γ m) :
    PBd Γ fun i => periodRoundingEventBound (m i) := by
  unfold periodRoundingEventBound
  poly

theorem periodSchedulerRequestEventBound_bounded {Γ : Ctx} {n δ D k : Γ.ι → ℕ}
    (hn : PolyU Γ n) (hδ : PolyU Γ δ) (hD : PolyU Γ D) (hk : PBd Γ k) (space : Roomy Γ δ D)
    (two : ∀ i, 2 ≤ δ i) :
    PBd Γ fun i => periodSchedulerRequestEventBound (n i) (δ i) (D i) (k i) := by
  let r i := periodSchedulerSamplingRank (n i) (δ i) (D i)
  let m i := periodSchedulerTableauCount (δ i) (D i)
  have hr := (periodSchedulerSamplingRank_poly hn hδ hD space).bd
  have hm : PBd Γ m := space.of_le fun i => by
    unfold m periodSchedulerTableauCount room
    refine (Nat.pow_le_pow_left (by omega : D i + 1 ≤ 2 * D i + 2) _).trans ?_
    exact Nat.pow_le_pow_right (by positivity) (by nlinarith [two i])
  have h₀ := periodRoundingEventBound_bounded (m := r) hr
  have h₁ := periodRoundingEventBound_bounded hm
  have rounds : PBd Γ fun i => tableauRoundCount (r i) (cLow (δ i)) := by
    have hd : Poly Γ fun i => cLow (δ i) := cLow.poly hδ
    exact (tableauRoundCount_poly (periodSchedulerSamplingRank_poly hn hδ hD space).toPoly hd).bd
  have h₂ : PBd Γ fun i => periodHistoryEventBound (tableauRoundCount (r i) (cLow (δ i))) := by
    unfold periodHistoryEventBound
    poly
  have h₃ : PBd Γ fun i => periodImprovementAttempts (r i) (n i) :=
    (periodImprovementAttempts_poly (periodSchedulerSamplingRank_poly hn hδ hD space).toPoly hn.toPoly).bd
  unfold periodSchedulerRequestEventBound periodSchedulerImprovementEventBound periodSchedulerRoundEventBound
  unfold periodTripleEventBound
  dsimp only
  poly [r,m]

theorem periodDeterminantEventBound_bounded {Γ : Ctx} {p n D : Γ.ι → ℕ}
    (hp : PolyU Γ p) (hn : PolyU Γ n) (hD : PolyU Γ D) :
    PBd Γ fun i => periodDeterminantEventBound (p i) (n i) (D i) := by
  have J := (periodSeedDepth_poly hp.toPoly hn.toPoly).bd
  have repeats := ((hD.toPoly.nat_add (Poly.const 1)).un_size.un_add (Poly.un_const 3)).bd
  unfold periodDeterminantEventBound
  dsimp only
  poly

theorem periodSchedulerGap_bounded {Γ : Ctx} {p n δ : Γ.ι → ℕ} {η a : Γ.ι → ℚ}
    (hp : PolyU Γ p) (hn : PolyU Γ n) (hδ : PolyU Γ δ) (hη : Poly Γ η)
    (ok : ∀ i, ParOk (periodCalibration (p i) (n i), δ i, η i))
    (ha : PBdR Γ fun i => (a i : ℝ)) (space : Roomy Γ δ fun i => (periodSchedulerSetting (ok i)).D) :
    PBd Γ fun i => ⌈2 * max 0 ((a i : ℝ) + (periodSchedulerSetting (ok i)).c 2 +
      (periodSchedulerSetting (ok i)).cQ + 2)⌉₊ := by
  let P i := periodSchedulerSetting (ok i)
  let N i := periodCalibration (p i) (n i)
  let Θ i := periodSchedulerTheta (p i) (n i) (δ i) (η i)
  obtain ⟨_,hD,_,_⟩ := periodSchedulerSetting_poly hp hn hδ hη ok space
  have hN : PBd Γ N := hD.bd.of_le fun i => periodCalibration_le_schedulerD (ok i)
  have err : PBdR Γ fun i => (P i).c 2 := PBdR.cErr hN (fun i => (P i).one_le_N) hδ.bd (.const 2)
  have num : Poly Γ Θ := (periodSchedulerSetting_poly hp hn hδ hη ok space).2.2.2
  have loss : PBdR Γ fun i => (P i).cQ := ((PBdR.ofNat 22).mul (PLog.natCast num)).congr fun i => by
    rw [periodSchedulerSetting_cQ (ok i), Rat.cast_natCast]
  exact ((PBdR.ofNat 2).mul (PBdR.zero.max (((ha.add err).add loss).add (PBdR.ofNat 2)))).ceil

end PrimeFiltration.OneField
