import SubexponentialFiltration.StageCalibration
import SubexponentialFiltration.AscendingTable

namespace SubexponentialFiltration

open QL QL.P01 QL.Shape QL.Square QL.Boot QL.Descent PrimeFiltration OneField Matrix Module NumberField

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
/-- The single stage calibration supplies all rounding, residual and
sketch tolerances for the actual binary partition. -/
theorem ascendingCalibration_bounds {m n j J b : ℕ}
    (hm : 0 < m) (hn : 0 < n) (hj : 2 ≤ j) (hJ : j ≤ J) :
    let P := stageCalibration m n J b
    let Θ := stageQuadricCalibration m n j
    let Z := nZ 2 (2*j)
    let t := tg 2 1
    4*latticeRoundingTheta (n*m) n Z*(2 : ℝ)^t ≤ P ∧
    32*periodQuadricErrorFactor (n*m) n Z*(4608*Real.exp 3*(800*(n : ℝ))^5)*b ≤ P ∧
    (2 : ℝ)^(2*t)*Real.log (80*(n : ℝ)*Z)*
      (128*((n*m^2 : ℕ) : ℝ)*(n : ℝ)^2)*Θ ≤ (P : ℝ)^2 ∧
    6*tableauRoundCount (writtenShapeRank ((2*j) • ω 2 1)) (cLow 2)*
      (sketchBatchSize n (3*nZ 2 (2*j)) (tg 2 1) (cLow 2))^2+1 ≤ Θ := by
  intro P Θ Z t
  obtain ⟨_,theta,_,_,shape⟩ := stageCalibration_bounds (b := b) hm hn (by omega : 1 ≤ j) hJ
  change Θ ≤ P at theta
  have tr : (Θ : ℝ) ≤ P := by exact_mod_cast theta
  have shape' : (Θ : ℝ)*(4608*Real.exp 3*(800*(n : ℝ))^5)*b ≤ P := shape
  have cal : PeriodSchedulerImprovementBudget (n*m) n 2 1 j (2*j+1) Θ :=
    binaryCalibration_numeric (n*m) n j (2*j+1) (Nat.mul_pos hn hm) hn (by omega) (by omega)
  clear shape
  clear_value P Θ
  refine ⟨cal.rounding.trans tr, ?_, ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right cal.shape (by positivity)) (Nat.cast_nonneg b)).trans shape'
  · have hp : (128*((n*m^2 : ℕ) : ℝ)*(n : ℝ)^2) ≤
        (128*((n*m : ℕ) : ℝ)^2*(n : ℝ)^2) := by
      push_cast
      have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
      gcongr
      rw [mul_pow]
      have h : (n : ℝ) ≤ (n : ℝ)^2 := by
        simpa only [pow_one] using pow_le_pow_right₀ hnr (by decide : 1 ≤ 2)
      gcongr
    have hz : 1 ≤ Z := by
      have p : 0 < Z := by dsimp only [Z,nZ]; positivity
      exact p
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hz' : (1 : ℝ) ≤ Z := by exact_mod_cast hz
    have log0 : 0 ≤ Real.log (80*(n : ℝ)*Z) := Real.log_nonneg (by
      calc
        (1 : ℝ) ≤ 80*1*1 := by norm_num
        _ ≤ _ := by gcongr)
    have tmp := (mul_le_mul_of_nonneg_left hp
      (mul_nonneg (by positivity : 0 ≤ (2 : ℝ)^(2*t)) log0)).trans cal.tail
    exact (mul_le_mul_of_nonneg_right tmp (Nat.cast_nonneg Θ)).trans
      (by rw [pow_two]; exact mul_le_mul tr tr (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  · rw [binaryShapeRank_row]
    apply (Nat.cast_le (α := ℝ)).mp
    push_cast
    exact cal.sketch

theorem ascendingTable_initial {n A : ℕ} {F : Type} [Field F] [NumberField F]
    [IsTotallyReal F] {θ : Basis (Fin n) ℚ F} {T : Fin n → Fin n → Fin n → ℚ}
    (hT : IsMultiplicationTable θ T) (one : Fin n → ℚ) (hOne : θ.equivFun.symm one = 1)
    (U : LatData F (Fin 2)) (L : StoredRow n 1)
    (good : (U.weylN (1 • ω 2 1)).IsMajorized (decodeWeylMajorant θ ⟨_,L⟩).2)
    (X : ℚ) (r : ℕ → ℚ) (cap : L.2.2 ≤ 2*A*X) :
    AscendingRows θ U X (binarySchedule A r) 2 (binaryInitialRows T one L) := by
  obtain ⟨g₀,s₀,g₂,s₂⟩ := binaryInitialRows_spec hT one hOne U L good
  intro k hk
  have cases : k = 0 ∨ k = 1 := by omega
  rcases cases with rfl | rfl
  · exact ⟨g₀,by rw [s₀]; norm_num [binarySchedule]⟩
  · refine ⟨g₂,?_⟩
    rw [s₂]
    calc
      _ ≤ (2*A*X)^2 := pow_le_pow_left₀ good.s_pos.le cap _
      _ = _ := by simp [binarySchedule]; ring

end SubexponentialFiltration
