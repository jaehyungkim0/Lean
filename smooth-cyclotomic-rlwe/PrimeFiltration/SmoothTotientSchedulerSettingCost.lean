import PrimeFiltration.PrimePowerSchedulerBudget
import PrimeFiltration.PeriodSchedulerThetaCost

namespace PrimeFiltration

open QL QL.Approx QL.Boot QL.Shape QL.Square OneField Real

/-- The numerical scheduler degree is at most the column budget. -/
theorem schedulerDegree_le_settingD [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]
    {N δ : ℕ} {η : ℚ} (h : ParOk (N, δ, η)) : N ≤ (setting h).D := by
  have n1 : (1 : ℝ) ≤ N := by exact_mod_cast h.one_le
  have logN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg n1
  have log2N : Real.log N ≤ Real.log (2*(N : ℝ)) :=
    Real.log_le_log (by positivity) (by linarith)
  have logEta : 0 ≤ Real.log (1/(η : ℝ)) :=
    Real.log_nonneg (one_le_one_div h.cast_pos h.cast_le_one)
  have first : Real.log (N : ℝ) ≤ bigL N δ η := by
    unfold bigL
    linarith [sq_nonneg (δ : ℝ)]
  have second : bigL N δ η ≤ (Const.CM : ℝ) * bigL N δ η :=
    le_mul_of_one_le_left (logN.trans first) (by norm_num [Const.CM])
  have size : (N : ℝ) ≤ (setting h).M := by
    have e := Real.exp_le_exp.2 (first.trans second)
    rw [Real.exp_log (by positivity)] at e
    exact e.trans (near_MOf h).le
  have z := (setting h).M_le_D
  exact (Nat.cast_le.1 size).trans (by omega)

set_option maxHeartbeats 1600000 in
theorem smoothSchedulerSetting_poly
    {Γ : Ctx} {N δ : Γ.ι → ℕ} {η : Γ.ι → ℚ}
    (hN : Poly Γ N) (hδ : PolyU Γ δ) (hη : Poly Γ η)
    (ok : ∀ i, ParOk (N i, δ i, η i))
    (space : Roomy Γ δ fun i => (setting (ok i)).D) :
    (PolyU Γ fun i => (setting (ok i)).M) ∧
    (PolyU Γ fun i => (setting (ok i)).D) ∧
    (PolyU Γ fun i => (setting (ok i)).mc) ∧
    (PolyU Γ fun i => thetaOf (N i) (δ i) (setting (ok i)).D) := by
  let P i := setting (ok i)
  have sizes := Poly.num_sizes hN hδ hη ok
  have pD : Poly Γ (fun i => (P i).D) := sizes.snd.fst.congr fun _ => rfl
  have pM : Poly Γ (fun i => (P i).M) := sizes.fst.congr fun _ => rfl
  have pmc : Poly Γ (fun i => (P i).mc) := (Poly.num_mcOf hN hδ hη ok).congr fun _ => rfl
  have hD : PolyU Γ fun i => (P i).D := PolyU.of_bd pD
    (space.of_le fun i => by
      unfold room
      have nonzero : δ i ^ 2 ≠ 0 := pow_ne_zero _ ((ok i).2.1.trans_lt' two_pos).ne'
      exact (by omega : (P i).D ≤ 2 * (P i).D + 2).trans (Nat.le_self_pow nonzero _))
  have hM : PolyU Γ fun i => (P i).M := PolyU.of_le pM hD fun i => by exact MOf_le (ok i)
  have hmc : PolyU Γ fun i => (P i).mc := PolyU.of_le pmc hM fun i => mcOf_le (ok i)
  have hNB := hD.bd.of_le fun i => schedulerDegree_le_settingD (ok i)
  let X i := N i * room (δ i) (2*(P i).D)
  have hX : PBd Γ X := hNB.mul space
  have theta := ((PBd.const 4).mul ((hX.pow 2).pow Const.CTheta)).of_le fun i => by
    have h : N i * (2 * DOf (N i) (δ i) (η i) + 1) ^ δ i ^ 2 ≤ X i := by
      unfold X room
      change N i * (2 * (P i).D + 1) ^ δ i ^ 2 ≤ N i * (2 * (P i).D + 2) ^ δ i ^ 2
      gcongr
      omega
    exact_mod_cast (Approx.thetaOf_le_pow (ok i) h)
  exact ⟨hM,hD,hmc,PolyU.of_bd sizes.snd.snd theta⟩

theorem smoothSchedulerBatch_poly {Γ : Ctx} {n δ g j Q : Γ.ι → ℕ}
    (hn : PolyU Γ n) (hδ : PolyU Γ δ) (hg : Poly Γ g) (hj : PolyU Γ j)
    (gle : ∀ i, g i ≤ δ i) (hQ : PBd Γ Q)
    (budget : ∀ i, (sketchBatchSize (n i) (3*nZ (δ i) (2*j i)) (tg (δ i) (g i)) (cLow (δ i)) : ℝ) ^ 2 ≤ Q i) :
    PolyU Γ fun i => sketchBatchSize (n i) (3*nZ (δ i) (2*j i)) (tg (δ i) (g i)) (cLow (δ i)) := by
  refine PolyU.of_bd (tableauBatch_poly hn.toPoly hδ hg hj.toPoly gle) (hQ.of_le fun i => ?_)
  let b := sketchBatchSize (n i) (3*nZ (δ i) (2*j i)) (tg (δ i) (g i)) (cLow (δ i))
  have step : (b : ℝ) ≤ (b : ℝ)^2 := by
    exact_mod_cast (Nat.le_self_pow (by decide : 2 ≠ 0) b)
  exact_mod_cast step.trans (budget i)

end PrimeFiltration
