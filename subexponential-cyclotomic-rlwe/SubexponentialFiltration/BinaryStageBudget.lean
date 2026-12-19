import SubexponentialFiltration.BinaryStage

namespace SubexponentialFiltration

open QL QL.P01 QL.Shape QL.Square QL.Descent PrimeFiltration OneField Matrix Module NumberField
open Real

private theorem binaryAscentTop_scale_aux {n j : ℕ}
    (T : Fin n → Fin n → Fin n → ℚ) (one : Fin n → ℚ) (row : BinaryRowMajorants n) :
    (binaryAscentTop j T one row).2.2 = (row 2).2.2 * (row (2*j-2)).2.2 := by
  simp [binaryAscentTop,tableWeylMajorantProduct]

set_option maxHeartbeats 3000000 in
theorem binaryStage_quadricBudget
    {n m j A P Θ : ℕ} {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    {θ : Basis (Fin n) ℚ F} (T : Fin n → Fin n → Fin n → ℚ) (one : Fin n → ℚ)
    (U : LatData F (Fin 2)) (hj : 2 ≤ j)
    {X Xinner : ℚ} (hX : 1 ≤ X) (inMax : (Xinner : ℝ) ≤ P)
    (hA : 1 ≤ A) (Apow : IsPow2 (A : ℚ)) (hP : 2 ≤ P) (hΘ : Θ ≤ P)
    (hr : ℕ → ℚ)
    (base : 1+1/(200*(n : ℝ)) ≤ 4*(A : ℝ)^2)
    (rates : ∀ k ≥ 2, 1+1/(200*(n : ℝ)) ≤ (hr k : ℝ))
    (grow : ((2*j : ℕ) : ℝ) ≤ binarySchedule A hr (j-1))
    (row : BinaryRowMajorants n) (det : BinaryDetMajorants n)
    (rowGood : ∀ k < j, (U.weylN ((2*k) • ω 2 1)).IsMajorized (decodeWeylMajorant θ ⟨_,row (2*k)⟩).2)
    (rowCap : ∀ k < j, ((row (2*k)).2.2 : ℝ) ≤ (X : ℝ)^(2*k)*binarySchedule A hr k)
    {Bdet : ℝ} (hBdet : 0 < Bdet) (detCap : ∀ k ≤ 2*j, ((det k).2.2 : ℝ) ≤ Bdet^2)
    (roundBudget : let C := calculus U binaryInterior j
      4*latticeRoundingTheta (n*m) n C.nZ*(2 : ℝ)^C.t ≤ P)
    (shapeBudget : let C := calculus U binaryInterior j
      32 * periodQuadricErrorFactor (n*m) n C.nZ * (4608*Real.exp 3*(800*(n : ℝ))^5) * Bdet ≤ P)
    (wide : 512*((n*m^2 : ℕ) : ℝ)*(n : ℝ)^2*((Θ : ℝ)+1) ≤ P) :
    let C := calculus U binaryInterior j
    let p := binaryAscentParameters (2*j) A P (X^(2*j)*binarySchedule A hr (j-1))
    0 < p.center ∧ 0 < p.level ∧ ∃ μ : ℝ, 0 < μ ∧
      (∑ a with a ≠ ⊥, (C.w a : ℝ) * √((binaryAscendComponent T one row det a.1).2.2 : ℝ)) ≤ μ ∧
      latticeRoundingTheta (n*m) (finrank ℚ F) C.nZ *
        √((binaryAscentTop j T one row).2.2 : ℝ) * (2 : ℝ)^C.t ≤ (p.center/4 : ℚ) ∧
      32*periodQuadricErrorFactor (n*m) (finrank ℚ F) C.nZ*μ ≤ (p.level : ℝ) := by
  intro C p
  let S := binarySchedule A hr
  let Uq := X^(2*j)*S (j-1)
  have dim : finrank ℚ F = n := by simpa using finrank_eq_card_basis θ
  have np : 0 < n := dim ▸ finrank_pos
  have nOne : 1 ≤ n := Nat.succ_le_iff.mpr np
  have sp : (0 : ℝ) < S (j-1) := lt_of_lt_of_le (by positivity) grow
  have xp : 0 < X := zero_lt_one.trans_le hX
  have Upos : 0 < Uq := mul_pos (pow_pos xp _) (Rat.cast_pos.mp sp)
  obtain ⟨_, _, lp, ip, _, ilo, _, _, _⟩ :=
    binaryAscentParameters_spec (show 4 ≤ 2*j by omega) hA hP Apow Upos inMax
      (by exact_mod_cast hΘ) wide
  have lamEq : (p.level : ℝ) = 2*(P : ℝ)^2*(Uq : ℝ)/(2*(j : ℝ)) := by
    dsimp only [p,binaryAscentParameters,Uq,S]
    push_cast
    ring
  have rowPos k (lt : k < j) : (0 : ℝ) ≤ (row (2*k)).2.2 := Rat.cast_nonneg.mpr (rowGood k lt).s_pos.le
  have weighted := binaryWeightedBudget nOne U T one row det hj (by exact_mod_cast hX : (1 : ℝ) ≤ X) hBdet.le base rates
    (fun k hk => ⟨rowPos k hk,rowCap k hk⟩) detCap
  let coefW := 4608*Real.exp 3*(800*(n : ℝ))^5
  let μ := coefW*(Bdet*(Uq : ℝ))/(2*(j : ℝ))
  have muPos : 0 < μ := by dsimp [μ,coefW]; positivity
  have weight' : ∑ a with a ≠ ⊥, (C.w a : ℝ) * √((binaryAscendComponent T one row det a.1).2.2 : ℝ) ≤ μ := by
    simpa only [C,μ,coefW,Uq,Rat.cast_mul,Rat.cast_pow] using weighted
  have sb : 32*periodQuadricErrorFactor (n*m) (finrank ℚ F) C.nZ*μ ≤ (p.level : ℝ) := by
    rw [dim,lamEq]
    have eq : 32*periodQuadricErrorFactor (n*m) n C.nZ*μ =
        (32*periodQuadricErrorFactor (n*m) n C.nZ*coefW*Bdet*(Uq : ℝ))/(2*(j : ℝ)) := by
      dsimp only [μ]
      ring
    rw [eq]
    apply div_le_div_of_nonneg_right _ (by positivity : (0 : ℝ) ≤ 2*(j : ℝ))
    have hP1 : (1 : ℝ) ≤ P := by exact_mod_cast (show 1 ≤ P by omega)
    calc
      (32*periodQuadricErrorFactor (n*m) n C.nZ*coefW*Bdet)*(Uq : ℝ) ≤ (P : ℝ)*(Uq : ℝ) := mul_le_mul_of_nonneg_right shapeBudget (Rat.cast_nonneg.mpr Upos.le)
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (by nlinarith only [mul_nonneg (sub_nonneg.mpr hP1) (Nat.cast_nonneg (α := ℝ) P)]) (by positivity)
  have top : ((binaryAscentTop j T one row).2.2 : ℝ) ≤ 4*(A : ℝ)^2*Uq := by
    rw [binaryAscentTop_scale_aux, show 2*j-2 = 2*(j-1) by omega, Rat.cast_mul]
    have r2 := rowCap 1 (by omega)
    have rj := rowCap (j-1) (by omega)
    have prod := mul_le_mul r2 rj (rowPos (j-1) (by omega)) ((rowPos 1 (by omega)).trans r2)
    refine prod.trans_eq ?_
    dsimp only [Uq,S,binarySchedule]
    push_cast
    rw [show 2*j = 2+2*(j-1) by omega, pow_add]
    ring
  have rb : latticeRoundingTheta (n*m) (finrank ℚ F) C.nZ *
        √((binaryAscentTop j T one row).2.2 : ℝ) * (2 : ℝ)^C.t ≤ (p.center/4 : ℚ) := by
    rw [dim,Rat.cast_div,Rat.cast_ofNat]
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 4)).2
    calc
      _ = (4*latticeRoundingTheta (n*m) n C.nZ*(2 : ℝ)^C.t)*
        √((binaryAscentTop j T one row).2.2 : ℝ) := by ring
      _ ≤ (P : ℝ)*√(4*(A : ℝ)^2*Uq) :=
        mul_le_mul roundBudget (Real.sqrt_le_sqrt top) (Real.sqrt_nonneg _) (Nat.cast_nonneg _)
      _ ≤ _ := ilo
  exact ⟨ip, lp, μ, muPos, weight', rb, sb⟩

end SubexponentialFiltration
