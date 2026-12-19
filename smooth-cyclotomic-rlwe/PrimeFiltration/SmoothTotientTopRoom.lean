import PrimeFiltration.SmoothTotientTowerMachineCap
import PrimeFiltration.SmoothTotientExactAssemblyCost
import PrimeFiltration.PrimePowerTowerRoom

namespace PrimeFiltration

open QL QL.P01 QL.Boot QL.Approx Real OneField

/-- The nonrecursive room used by the split-prime modifications and the
top scheduler. The recursive room is added independently. -/
noncomputable def smoothFiltrationRoom {m cap n δ : ℕ} [NeZero m]
    (ok : ParOk (primePowerCalibration cap m n, δ, periodExactTolerance n)) : ℕ :=
  max m (max ((leastCyclotomicSplitPrime m)^(δ*δ)) (room δ (2*(setting ok).D)))

theorem smoothFiltrationRoom_poly {Γ : Ctx} {m cap n δ : Γ.ι → ℕ} [∀ i, NeZero (m i)]
    (hm : PolyU Γ m) (hc : PolyU Γ cap) (hn : PolyU Γ n) (hδ : PolyU Γ δ)
    (large : ∀ i, 2 ≤ m i)
    (ok : ∀ i, ParOk (primePowerCalibration (cap i) (m i) (n i), δ i, periodExactTolerance (n i))) :
    Poly Γ fun i => smoothFiltrationRoom (ok i) := by
  have eta : Poly Γ fun i => periodExactTolerance (n i) :=
    (QL.Poly.const (1:ℚ)).rat_div ((QL.Poly.const 4).rat_mul hn.toPoly.rat_natCast)
  have sizes := Poly.num_sizes (primePowerCalibration_poly hc hm.toPoly hn) hδ eta ok
  have rr := ((QL.Poly.const 2).nat_mul sizes.snd.fst |>.nat_add (QL.Poly.const 2)).nat_pow (hδ.un_pow 2)
  have split := (cyclotomic_splitPrime_poly hm large).nat_pow (hδ.un_mul hδ)
  exact hm.toPoly.nat_max (split.nat_max rr)

theorem smoothFiltrationRoom_bound (R : ℕ) :
    ∃ A : ℕ, ∀ {m cap n δ b : ℕ} [NeZero m],
      2 ≤ m → 2 ≤ b → cap ≤ b → n ≤ m → δ ≤ R →
      ∀ (ok : ParOk (primePowerCalibration cap m n, δ, periodExactTolerance n)),
      (smoothFiltrationRoom ok : ℝ) ≤ exp (A*periodSmoothSize m b) := by
  obtain ⟨E,split⟩ := cyclotomic_splitPrime_polynomial
  let B := (Const.CM+4)*R^2
  let A := R^2+27*B+Const.CD*R^4+6*B+E*R^2+1
  refine ⟨A,fun {m cap n δ b} _ hm hb small deg rank ok => ?_⟩
  let S := periodSmoothSize m b
  have S1 : 1 ≤ S := periodSmoothSize_one_le (NeZero.pos m) hb
  have Sl : log (2*(m : ℝ)) ≤ S := periodSmoothSize_log_le (NeZero.pos m) hb
  have mp : (0 : ℝ) < m := Nat.cast_pos.2 (NeZero.pos m)
  have ml : log (m : ℝ) ≤ S := (log_le_log mp (by linarith)).trans Sl
  have b4 : (b : ℝ)^2 ≤ S := by
    have B1 : (1 : ℝ) ≤ b := by exact_mod_cast hb.trans' (by decide)
    have le : (b : ℝ)^2 ≤ (b : ℝ)^4 := pow_le_pow_right₀ B1 (by decide)
    have pos : 0 ≤ log (2*(m : ℝ)) := log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2*m))
    exact le.trans (le_add_of_nonneg_left (mul_nonneg (sq_nonneg _) pos))
  have two : log 2 ≤ 1 := by interval
  have c0 : (0 : ℝ) ≤ cap := Nat.cast_nonneg _
  have bs : (cap : ℝ)^2 ≤ S := (pow_le_pow_left₀ c0 (Nat.cast_le.2 small) _).trans b4
  have nonneg : 0 ≤ log (m : ℝ) := log_nonneg (by exact_mod_cast hm.trans' (by decide : 1 ≤ 2))
  have eta : (1 : ℝ) / (periodExactTolerance n : ℝ) ≤ 4*m := by
    unfold periodExactTolerance
    push_cast
    by_cases h : n = 0
    · simp [h]
    · rw [one_div_div, div_one]
      gcongr
  rw [smoothFiltrationRoom, Nat.cast_max, Nat.cast_max]
  refine max_le ?_ (max_le ?_ ?_)
  · apply (log_le_iff_le_exp mp).mp
    exact ml.trans (le_mul_of_one_le_left (zero_le_one.trans S1) (by
      have h : 1 ≤ A := by dsimp [A]; omega
      exact_mod_cast h))
  · have h : (leastCyclotomicSplitPrime m)^(δ*δ) ≤ m^(E*R^2) := by
      refine (Nat.pow_le_pow_left (split m hm) _).trans ?_
      rw [← pow_mul]
      apply Nat.pow_le_pow_right (by omega)
      exact Nat.mul_le_mul_left _ (by rw [pow_two]; exact Nat.mul_le_mul rank rank)
    refine (Nat.cast_le.2 h).trans ?_
    rw [Nat.cast_pow, ← exp_log mp, ← exp_nat_mul]
    apply exp_le_exp.mpr
    have major := mul_le_mul_of_nonneg_left ml (Nat.cast_nonneg (E*R^2))
    have con : (E*R^2 : ℕ) ≤ A := by dsimp [A]; omega
    exact major.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 con) (zero_le_one.trans S1))
  · let a := R^2 + (23+4*cap^2)*B + Const.CD*R^4
    have r := primePowerTowerRoom_le (R := R) deg rank ok eta
    refine (Nat.cast_le.2 r).trans ?_
    change ((2^a*m^(6*B) : ℕ) : ℝ) ≤ exp ((A : ℝ)*S)
    have eq : ((2^a*m^(6*B) : ℕ) : ℝ) = exp ((a : ℝ)*log 2 + (6*B : ℕ)*log (m : ℝ)) := by
      rw [exp_add, exp_nat_mul, exp_nat_mul, exp_log (by norm_num), exp_log mp, Nat.cast_mul,
        Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
    rw [eq]
    apply exp_le_exp.mpr
    refine (add_le_add (mul_le_of_le_one_right (Nat.cast_nonneg _) two)
      (mul_le_mul_of_nonneg_left ml (Nat.cast_nonneg (6*B)))).trans ?_
    dsimp [A,a]
    push_cast
    have hR := mul_le_mul_of_nonneg_left S1 (show 0 ≤ (R : ℝ)^2 + 23*B + Const.CD*(R : ℝ)^4 by positivity)
    have hc := mul_le_mul_of_nonneg_left bs (show 0 ≤ (4:ℝ)*B by positivity)
    have eh : 0 ≤ ((E : ℝ)*(R : ℝ)^2+1)*S := by positivity
    nlinarith only [hR,hc,eh]

end PrimeFiltration
