import SubexponentialFiltration.GeneralFormCheck
import SubexponentialFiltration.WrittenParentBasis
import SubexponentialFiltration.WrittenSeed
import SubexponentialFiltration.PlaneMaximum
import QL.P01.MajorRules

namespace SubexponentialFiltration

open QL QL.P01 QL.Shape PrimeFiltration OneField Matrix Module NumberField

def valuePairCoord {n : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (x : WrittenLattice n 2) (i j : Fin (2*n)) (k : Fin n) :=
  periodDotProduct T (periodParentRows x i)
    (fun u => periodDotProduct T (x.2 u) (periodParentRows x j)) k

def valueCommonDen {n : ℕ} (T : Fin n → Fin n → Fin n → ℚ) (x : WrittenLattice n 2) : ℕ :=
  ∏ a : Fin (2*n) × Fin (2*n) × Fin n, (valuePairCoord T x a.1 a.2.1 a.2.2).den

/-- A polynomial grid horizon from a single integral multiple of the
supplied metric in the supplied lattice basis. -/
def valueHorizon {n : ℕ} (T : Fin n → Fin n → Fin n → ℚ) (x : WrittenLattice n 2) : ℕ :=
  256*n*((2*valueCommonDen T x).log2+1)

private theorem periodDotProduct_scale {n r : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (a b : Fin r → Fin n → ℚ) (q : ℚ) :
    periodDotProduct T (q • a) b = q • periodDotProduct T a b ∧
    periodDotProduct T a (q • b) = q • periodDotProduct T a b := by
  constructor
  · ext i
    simp only [periodDotProduct,periodProduct,periodRegular,Finset.sum_apply,Pi.smul_apply,
      smul_eq_mul,mulVec,dotProduct,Matrix.of_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    simp only [mul_assoc]
    rw [← Finset.mul_sum,mul_assoc]
  · ext i
    simp only [periodDotProduct,periodProduct,periodRegular,Finset.sum_apply,Pi.smul_apply,
      smul_eq_mul,mulVec,dotProduct,Matrix.of_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    ring

set_option maxHeartbeats 1700000 in
theorem valueCommonDen_accept {n : ℕ} {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    {θ : Basis (Fin n) ℚ F} {T : Fin n → Fin n → Fin n → ℚ}
    (hT : IsMultiplicationTable θ T)
    (x : WrittenLattice n 2) (U : LatData F (Fin 2)) (hx : IsEncodingOf θ x U.lat) (v₀ : Place F) :
    let C : ℚ := valueCommonDen T x
    0 < C ∧ generalFormAccept T x C 1 (C • x.2) := by
  classical
  intro C
  have cp : 0 < valueCommonDen T x := Finset.prod_pos fun _ _ => Rat.den_pos _
  refine ⟨by dsimp [C]; exact_mod_cast cp,?_⟩
  have chk (i j : Fin (2*n)) (k : Fin n) :
      (periodDotProduct T (periodParentRows x i)
        (fun u => periodDotProduct T ((C • x.2) u) (periodParentRows x j)) k).den = 1 := by
    have inner : (fun u => periodDotProduct T ((C • x.2) u) (periodParentRows x j)) =
        C • fun u => periodDotProduct T (x.2 u) (periodParentRows x j) := by
      funext u
      exact (periodDotProduct_scale T (x.2 u) (periodParentRows x j) C).1
    rw [inner,(periodDotProduct_scale T _ _ C).2]
    let f (a : Fin (2*n) × Fin (2*n) × Fin n) :=
      (valuePairCoord T x a.1 a.2.1 a.2.2).den
    let t : Fin (2*n) × Fin (2*n) × Fin n := (i,j,k)
    let r := valuePairCoord T x i j k
    change (C*r).den = 1
    have dvd : f t ∣ ∏ a, f a := Finset.dvd_prod_of_mem f (Finset.mem_univ t)
    change r.den ∣ valueCommonDen T x at dvd
    obtain ⟨b,eq⟩ := dvd
    have eqC : C = (r.den : ℚ)*b := by dsimp only [C]; exact_mod_cast eq
    have eqr : (r.den : ℚ)*r = (r.num : ℚ) := calc
      _ = (r.den : ℚ)*(r.num/r.den) := congrArg (fun q : ℚ => (r.den : ℚ)*q) (Rat.num_div_den r).symm
      _ = _ := mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr r.den_nz)
    rw [eqC,mul_right_comm,eqr]
    have cast : (r.num : ℚ)*(b : ℚ) = (((r.num * (b : ℤ)) : ℤ) : ℚ) := by
      push_cast
      rfl
    exact (congrArg Rat.den cast).trans (Rat.den_intCast (r.num * (b : ℤ)))
  have li : (1/3 : ℚ) ≤ C := by
    have q : (1 : ℚ) ≤ C := by dsimp only [C]; exact_mod_cast cp
    linarith
  refine ⟨chk,?_,?_⟩
  · apply (periodTraceGram_psd_of_table hT _).mpr
    intro v
    have eq : ((C • x.2-(1/3 : ℚ) • x.2).map θ.equivFun.symm).map v =
        ((C-(1/3 : ℚ) : ℚ) : ℝ) • U.T.map v := by
      rw [← primePowerLatDataMetric_eq x U hx v₀]
      ext i j
      simp only [Matrix.map_apply,Matrix.sub_apply,Matrix.smul_apply,map_sub,map_smul,Rat.smul_def,map_mul,
        map_ratCast,sub_mul,Rat.cast_sub,smul_eq_mul]
    rw [eq]
    exact (U.pos v).posSemidef.smul (Rat.cast_nonneg.mpr (sub_nonneg.mpr li))
  · rw [mul_one,sub_self]
    apply (periodTraceGram_psd_of_table hT _).mpr
    intro v
    have eq : ((0 : WrittenPlaneForm n).map θ.equivFun.symm).map v = 0 := by
      ext i j
      simp
    rw [eq]
    exact Matrix.PosSemidef.zero

theorem valueHorizon_correct {n : ℕ} {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    {θ : Basis (Fin n) ℚ F} {T : Fin n → Fin n → Fin n → ℚ}
    (hT : IsMultiplicationTable θ T) (B : Basis (Fin n) ℤ (𝓞 F)) (hB : ∀ i, (B i : F) = θ i)
    (x : WrittenLattice n 2) (U : LatData F (Fin 2)) (hx : IsEncodingOf θ x U.lat) (v₀ : Place F)
    (hn : 0 < n) (degree : U.lat.deg ≤ 0) :
    planeMaximum U.lat ≤ (valueHorizon T x : ℝ)/(256*n) := by
  obtain ⟨cp,acc⟩ := valueCommonDen_accept hT x U hx v₀
  let C := valueCommonDen T x
  have cpN : 0 < C := by exact_mod_cast cp
  have p := (generalFormAccept_iff hT B hB x U hx v₀ _ _ _ (writtenParentRows_span x hx)).mp acc
  have q := writtenPlaneSeed_spec θ U x hx v₀ ((C : ℚ) • x.2) (2*C)
    (by positivity) p.1 (by simpa only [mul_one,show (2*(C : ℚ)/2) = C by ring] using p.2.2)
  have bound (W : U.lat.Saturated) (rk : moduleRank W.1 = 1) :
      U.lat.metric.degree W.1 ≤ Real.log (2*C : ℝ)/2 := by
    have z := LatData.rule_weak (by decide : 0 < (1 : ℕ)) (by decide : (1 : ℕ) < 2) q.1 rk
    have scale := q.2
    change 2*(1 : ℕ)*U.lat.metric.degree W.1 ≤ Real.log
      (((writtenPlaneSeed x ((C : ℚ) • x.2) (2*C)).2.2 : ℚ) : ℝ) at z
    rw [scale] at z
    push_cast at z
    linarith
  have big : Real.log (2*C : ℝ)/2 ≤ ((2*C).log2+1 : ℕ) := by
    have b := ((Nat.log2_lt (show 2*C ≠ 0 by positivity)).mp (Nat.lt_succ_self _)).le
    have bd : (2*(C : ℝ)) ≤ (2 : ℝ)^((2*C).log2+1) := by exact_mod_cast b
    have h := Real.log_le_log (by positivity) bd
    rw [Real.log_pow] at h
    have g := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2))
      (Nat.cast_nonneg (α := ℝ) ((2*C).log2+1))
    nlinarith only [h,g,Nat.cast_nonneg (α := ℝ) ((2*C).log2+1)]
  have eq : (valueHorizon T x : ℝ)/(256*n) = ((2*C).log2+1 : ℕ) := by
    unfold valueHorizon
    push_cast
    rw [mul_div_cancel_left₀ _ (by positivity)]
  rw [eq]
  exact (planeMaximum_spec U.lat degree).2.2 _ (Nat.cast_nonneg _) (fun W rk => (bound W rk).trans big)

end SubexponentialFiltration
