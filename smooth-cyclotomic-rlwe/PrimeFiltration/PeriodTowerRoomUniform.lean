import PrimeFiltration.PeriodTowerResetRoom

namespace PrimeFiltration.OneField

open QL QL.Approx QL.Boot Real

noncomputable def periodSmoothSize (p b : ℕ) : ℝ :=
  (b : ℝ)^2 * log (2*(p:ℝ)) + (b:ℝ)^4

theorem periodSmoothSize_log_le {p b : ℕ} (hp : 0 < p) (hb : 2 ≤ b) :
    log (2*(p:ℝ)) ≤ periodSmoothSize p b := by
  have p1 : (1:ℝ) ≤ p := by exact_mod_cast hp
  have b1 : (1:ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  have log0 := log_nonneg (show 1 ≤ 2 * (p:ℝ) by linarith)
  unfold periodSmoothSize
  exact (le_mul_of_one_le_left log0 (one_le_pow₀ b1)).trans (le_add_of_nonneg_right (by positivity))

theorem periodSmoothSize_one_le {p b : ℕ} (hp : 0 < p) (hb : 2 ≤ b) :
    1 ≤ periodSmoothSize p b := by
  have p1 : (1:ℝ) ≤ p := by exact_mod_cast hp
  have b1 : (1:ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  have log0 := log_nonneg (show 1 ≤ 2 * (p:ℝ) by linarith)
  exact (one_le_pow₀ b1 (n := 4)).trans (le_add_of_nonneg_left (by positivity))

theorem periodTowerProperRoom_le :
    ∃ C : ℕ, ∀ {k b : ℕ} (q : PeriodTowerQuery (k+1)), 2 ≤ b →
      periodTowerPrimeBound q.1.conductor ≤ b →
      (periodTowerProperRoom q : ℝ) ≤ exp (C * periodSmoothSize q.1.conductor b) := by
  obtain ⟨C,room⟩ := periodTowerRoom_le 2
  refine ⟨C+1,?_⟩
  intro k b q b2 b0
  let p := q.1.conductor
  let n := (periodTowerChildFieldData q.1).1
  let d := (periodTowerCanonicalInput q).1
  let h := q.2.1
  let c := periodTowerChildFieldData_valid h (periodTowerProper_degree q)
  let s := periodSmoothSize p b
  have S1 : 1 ≤ s := periodSmoothSize_one_le h.prime.pos b2
  have D : d ≤ b := (periodTowerProperCore_rank q).le.trans
    ((periodTowerChildFieldData_relative_bound h (periodTowerProper_degree q)).trans b0)
  have p1 : (1:ℝ) ≤ p := by exact_mod_cast h.prime.pos
  have pn : (p:ℝ) ≤ exp s :=
    (p1.trans_lt' zero_lt_one |> fun hp => (log_le_log_iff hp (exp_pos s)).1 <| by
      rw [log_exp]
      exact (log_le_log hp (by linarith)).trans (periodSmoothSize_log_le h.prime.pos b2))
  have r := room (p := p) (n := n) (δ := 2*d) (b := b) (η := 1) h.prime.pos c.degree_pos
    (periodTowerData_degree_le c) b0 b2 (Nat.mul_le_mul_left 2 D)
    (periodTowerProperCoreOk q) (by norm_num; linarith)
  have ep : exp s ≤ exp (↑(C+1)*s) := exp_le_exp.mpr (by push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) C])
  have er : exp ((C:ℝ)*s) ≤ exp (↑(C+1)*s) := exp_le_exp.mpr (by push_cast; nlinarith)
  change (↑(max p (QL.room (2*d) (2*(periodSchedulerSetting (periodTowerProperCoreOk q)).D))) : ℝ) ≤ _
  rw [Nat.cast_max]
  exact max_le (pn.trans ep) (r.trans er)

end PrimeFiltration.OneField
