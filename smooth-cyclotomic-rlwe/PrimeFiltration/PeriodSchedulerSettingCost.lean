import PrimeFiltration.PeriodSchedulerSetting
import PrimeFiltration.PeriodSchedulerBudgets

namespace PrimeFiltration.OneField

open QL QL.P01 QL.Shape QL.Approx QL.Boot

/-- The setting has polynomial encoding size. The enumeration budget also
charges M, D and the certificate exponent by value. -/
theorem periodSchedulerSetting_poly {Γ : Ctx} {p n δ : Γ.ι → ℕ} {η : Γ.ι → ℚ}
    (hp : PolyU Γ p) (hn : PolyU Γ n) (hδ : PolyU Γ δ) (hη : Poly Γ η)
    (ok : ∀ i, ParOk (periodCalibration (p i) (n i), δ i, η i))
    (space : PBd Γ fun i => room (δ i) (2 * (periodSchedulerSetting (ok i)).D)) :
    (PolyU Γ fun i => (periodSchedulerSetting (ok i)).M) ∧
    (PolyU Γ fun i => (periodSchedulerSetting (ok i)).D) ∧
    (PolyU Γ fun i => (periodSchedulerSetting (ok i)).mc) ∧
    (Poly Γ fun i => periodSchedulerTheta (p i) (n i) (δ i) (η i)) := by
  let P i := periodSchedulerSetting (ok i)
  have N := periodCalibration_poly hp hn
  have sizes := Poly.num_sizes N hδ hη ok
  have hD : PolyU Γ fun i => (P i).D := PolyU.of_bd sizes.snd.fst
    (space.of_le fun i => by
      unfold room
      have nonzero : δ i ^ 2 ≠ 0 := pow_ne_zero _ ((ok i).2.1.trans_lt' two_pos).ne'
      exact (by omega : (P i).D ≤ 2 * (P i).D + 2).trans (Nat.le_self_pow nonzero _))
  have hM : PolyU Γ fun i => (P i).M := PolyU.of_le sizes.fst hD fun i => MOf_le (ok i)
  have hmc : PolyU Γ fun i => (P i).mc := PolyU.of_le (Poly.num_mcOf N hδ hη ok) hM fun i =>
    mcOf_le (ok i)
  exact ⟨hM,hD,hmc,sizes.snd.snd⟩

/-- The Gaussian rank is bounded by the same enumeration budget times
the physical field degree. -/
theorem periodSchedulerSamplingRank_poly {Γ : Ctx} {n δ D : Γ.ι → ℕ}
    (hn : PolyU Γ n) (hδ : PolyU Γ δ) (hD : PolyU Γ D)
    (space : PBd Γ fun i => room (δ i) (2 * D i)) :
    PolyU Γ fun i => periodSchedulerSamplingRank (n i) (δ i) (D i) := by
  have ex : PolyU Γ fun i => δ i * (δ i - 1) / 2 :=
    (hδ.un_mul (hδ.un_sub (Poly.un_const 1))).un_div (Poly.const 2)
  have base := (Poly.const 1).nat_add ((Poly.const 2).nat_mul hD.toPoly)
  refine PolyU.of_bd (hn.toPoly.nat_mul (base.nat_pow ex)) ?_
  apply hn.bd.mul (space.of_le fun i => ?_)
  unfold room
  have exponent : δ i * (δ i - 1) / 2 ≤ δ i^2 :=
    (Nat.div_le_self ..).trans (by rw [pow_two]; exact Nat.mul_le_mul_left _ (Nat.sub_le ..))
  exact (Nat.pow_le_pow_right (by positivity) exponent).trans (Nat.pow_le_pow_left (by omega) _)

end PrimeFiltration.OneField
