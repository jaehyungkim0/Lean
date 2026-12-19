import SubexponentialFiltration.AscentScales
import PrimeFiltration.PeriodQuadricScales

namespace SubexponentialFiltration

open QL PrimeFiltration OneField RankOne Real

/-- The numerical inputs to the split-scale ascent. The original tensor
metric enters only in its reference scale (U). The aspect parameter
depends only on the child quality and the tensor degree. -/
structure BinaryAscentParameters where
  aspect : ℕ
  level : ℚ
  center : ℚ
  transverse : ℚ
  pullback : ℚ

def binaryAscentParameters (m A P : ℕ) (U : ℚ) : BinaryAscentParameters :=
  let R := A*binaryAspectMultiplier m
  let lam := 2*(P : ℚ)^2*U/m
  let I := (P : ℚ)^2*rootAbove (4*(A : ℚ)^2*U) 2 1
  let ρ := (P : ℚ)*rootAbove lam 2 1
  ⟨R,lam,I,ρ,(R : ℚ)*ρ^2+(5/4*I)^2/R⟩

private theorem rootAboveTwoBounds {q : ℚ} (hq : 0 < q) :
    let y := (rootAbove q 2 1 : ℚ)
    0 < y ∧ √(q : ℝ) ≤ (y : ℝ) ∧ (y : ℝ)^2 ≤ 4*q := by
  intro y
  have p : (0 : ℝ) < q := by exact_mod_cast hq
  obtain ⟨lo, hi⟩ := rootAbove_spec (Real.sqrt_pos.2 p) (a := 2) (p := 1)
    (by decide) (by decide) (Real.sq_sqrt p.le)
  change √(q : ℝ) < (y : ℝ) at lo
  have top : (y : ℝ) ≤ 2*√(q : ℝ) := by simpa only [y, Nat.cast_one, div_one, one_add_one_eq_two] using hi
  have yp : (0 : ℝ) < y := (Real.sqrt_pos.2 p).trans lo
  refine ⟨Rat.cast_pos.mp yp, lo.le, ?_⟩
  calc
    (y : ℝ)^2 ≤ (2*√(q : ℝ))^2 := pow_le_pow_left₀ yp.le top 2
    _ = 4*q := by rw [mul_pow, Real.sq_sqrt p.le]; norm_num

set_option maxHeartbeats 1800000 in
theorem binaryAscentParameters_spec {m A P : ℕ} (hm : 4 ≤ m) (hA : 1 ≤ A)
    (hP : 2 ≤ P) (Apow : IsPow2 (A : ℚ)) {U : ℚ} (hU : 0 < U)
    {X Θ : ℚ} (Xle : (X : ℝ) ≤ P) (Θle : (Θ : ℝ) ≤ P)
    {d N : ℝ} (wide : 512*d*N^2*((Θ : ℝ)+1) ≤ P) :
    let a := binaryAscentParameters m A P U
    1 < a.aspect ∧ IsPow2 (a.aspect : ℚ) ∧ 0 < a.level ∧ 0 < a.center ∧ 0 < a.transverse ∧
    (P : ℝ)*√(4*(A : ℝ)^2*U) ≤ a.center ∧
    (P : ℝ)*√(a.level : ℝ) ≤ a.transverse ∧
    512*d*N^2*((Θ : ℝ)+1)*(a.aspect : ℝ)^2*(a.level : ℝ) ≤ (a.center : ℝ)^2 ∧
    ((3*Θ*a.level+3*(3/2*(A : ℚ)*X)*a.pullback : ℚ) : ℝ) ≤
      200*(P : ℝ)^5*(A : ℝ)^2*(U : ℝ)/√(m : ℝ) := by
  intro a
  let R := a.aspect
  let lam := a.level
  let I := a.center
  let ρ := a.transverse
  let H := (U : ℝ)
  have mR : (4 : ℝ) ≤ m := by exact_mod_cast hm
  have aR : (1 : ℝ) ≤ A := by exact_mod_cast hA
  have pR : (2 : ℝ) ≤ P := by exact_mod_cast hP
  have hUR : 0 < H := Rat.cast_pos.mpr hU
  have sm : 0 < √(m : ℝ) := Real.sqrt_pos.2 (by positivity)
  have ss : √(m : ℝ)^2 = m := Real.sq_sqrt (by positivity)
  have sm₂ : 2 ≤ √(m : ℝ) := (Real.le_sqrt (by norm_num) (by positivity)).2 (by simpa only [show (2 : ℝ)^2 = 4 by norm_num] using mR)
  rcases binaryAspectMultiplier_spec (show 1 ≤ m by omega) with ⟨wp, wlo, whi⟩
  have rlo : (A : ℝ)*√(m : ℝ) ≤ R := by
    dsimp only [R,a,binaryAscentParameters]
    push_cast
    gcongr
  have rhi : (R : ℝ) ≤ 2*(A : ℝ)*√(m : ℝ) := by
    dsimp only [R,a,binaryAscentParameters]
    push_cast
    calc
      (A : ℝ)*binaryAspectMultiplier m ≤ (A : ℝ)*(2*√(m : ℝ)) := by gcongr
      _ = _ := by ring
  have R₂ : 1 < R := by
    have : (2 : ℝ) ≤ R := (by gcongr : 1*2 ≤ (A : ℝ)*√(m : ℝ)).trans rlo |>.trans' (by norm_num)
    exact_mod_cast (show (1 : ℝ) < R by linarith only [this])
  have lEq : (lam : ℝ) = 2*(P : ℝ)^2*H/m := by simp [lam,a,H,binaryAscentParameters]
  have lp : 0 < lam := Rat.cast_pos.mp (by rw [lEq]; positivity)
  obtain ⟨ip,ilo,ihi⟩ := rootAboveTwoBounds (show 0 < (4*(A : ℚ)^2*U) by positivity)
  obtain ⟨rp,rlo',rhi'⟩ := rootAboveTwoBounds lp
  have iL : (P : ℝ)^2*√(4*(A : ℝ)^2*H) ≤ I := by
    simpa [I,a,H,binaryAscentParameters] using mul_le_mul_of_nonneg_left ilo (sq_nonneg (P : ℝ))
  have rL : (P : ℝ)*√(lam : ℝ) ≤ ρ := by
    simpa [ρ,a,lam,binaryAscentParameters] using mul_le_mul_of_nonneg_left rlo' (Nat.cast_nonneg (α := ℝ) P)
  have iPos : 0 < I := by dsimp only [I,a,binaryAscentParameters]; positivity
  have ρPos : 0 < ρ := by dsimp only [ρ,a,binaryAscentParameters]; exact mul_pos (by positivity) rp
  have iL' : 4*(P : ℝ)^4*(A : ℝ)^2*H ≤ (I : ℝ)^2 := by
    calc
      _ = ((P : ℝ)^2*√(4*(A : ℝ)^2*H))^2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) iL 2
  have iH : (I : ℝ)^2 ≤ 16*(P : ℝ)^4*(A : ℝ)^2*H := by
    have h := mul_le_mul_of_nonneg_left ihi (show 0 ≤ (P : ℝ)^4 by positivity)
    push_cast at h
    dsimp only [I,a,binaryAscentParameters]
    push_cast
    rw [mul_pow, ← pow_mul]
    convert h using 1
    ring
  have ρH : (ρ : ℝ)^2 ≤ 4*(P : ℝ)^2*lam := by
    have h := mul_le_mul_of_nonneg_left rhi' (sq_nonneg (P : ℝ))
    change ((↑((P : ℚ)*rootAbove lam 2 1)) : ℝ)^2 ≤ _
    rw [Rat.cast_mul, mul_pow, Rat.cast_natCast]
    linarith only [h]
  have rSq : (R : ℝ)^2 ≤ 4*(A : ℝ)^2*m := by
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) rhi 2).trans_eq ?_
    rw [mul_pow, ss]
    ring
  have wide' : 512*d*N^2*((Θ : ℝ)+1)*(R : ℝ)^2*(lam : ℝ) ≤ (I : ℝ)^2 := by
    calc
      _ ≤ (P : ℝ)*(R : ℝ)^2*(lam : ℝ) := by gcongr
      _ ≤ (P : ℝ)*(4*(A : ℝ)^2*m)*(lam : ℝ) := by gcongr
      _ = 8*(P : ℝ)^3*(A : ℝ)^2*H := by rw [lEq]; field_simp; ring
      _ ≤ 4*(P : ℝ)^4*(A : ℝ)^2*H := by
        have h := mul_le_mul_of_nonneg_right pR (show 0 ≤ 4*(P : ℝ)^3*(A : ℝ)^2*H by positivity)
        linarith only [show (2 : ℝ)*(4*(P : ℝ)^3*(A : ℝ)^2*H) ≤
          (P : ℝ)*(4*(P : ℝ)^3*(A : ℝ)^2*H) from h]
      _ ≤ _ := iL'
  have term₁ : (R : ℝ)*(ρ : ℝ)^2 ≤ 16*(P : ℝ)^4*(A : ℝ)*H/√(m : ℝ) := by
    calc
      _ ≤ (2*(A : ℝ)*√(m : ℝ))*(4*(P : ℝ)^2*lam) := mul_le_mul rhi ρH (sq_nonneg _) (by positivity)
      _ = _ := by
        rw [lEq]
        field_simp
        rw [ss]
        ring
  have term₂ : (5/4*(I : ℝ))^2/R ≤ 25*(P : ℝ)^4*(A : ℝ)*H/√(m : ℝ) := by
    calc
      _ ≤ (25*(P : ℝ)^4*(A : ℝ)^2*H)/((A : ℝ)*√(m : ℝ)) := by
        refine div_le_div_of_nonneg_left (by positivity) (by positivity) rlo |>.trans' ?_
        apply div_le_div_of_nonneg_right _ (by positivity)
        rw [mul_pow]
        linarith only [iH]
      _ = _ := by field_simp
  have bnd : (a.pullback : ℝ) ≤ 41*(P : ℝ)^4*(A : ℝ)*H/√(m : ℝ) := by
    change (((R : ℚ)*ρ^2+(5/4*I)^2/R : ℚ) : ℝ) ≤ _
    push_cast
    refine (add_le_add term₁ term₂).trans_eq ?_
    ring
  have lamBound : (lam : ℝ) ≤ 2*(P : ℝ)^2*(A : ℝ)^2*H/√(m : ℝ) := by
    rw [lEq]
    calc
      _ ≤ 2*(P : ℝ)^2*H/√(m : ℝ) := by
        apply div_le_div_of_nonneg_left (by positivity) sm
        calc
          √(m : ℝ) ≤ √(m : ℝ)^2 := by nlinarith only [mul_nonneg sm.le (show 0 ≤ √(m : ℝ)-1 by linarith)]
          _ = _ := ss
      _ ≤ _ := by
        apply div_le_div_of_nonneg_right _ sm.le
        have h := mul_le_mul_of_nonneg_left (one_le_pow₀ aR (n := 2)) (show 0 ≤ 2*(P : ℝ)^2*H by positivity)
        nlinarith only [h]
  have p5 : (P : ℝ)^3 ≤ (P : ℝ)^5 := pow_le_pow_right₀ (by linarith) (by decide)
  have aux : (3 : ℝ)*Θ*lam ≤ 6*(P : ℝ)^5*(A : ℝ)^2*H/√(m : ℝ) := by
    calc
      _ ≤ 3*(P : ℝ)*(2*(P : ℝ)^2*(A : ℝ)^2*H/√(m : ℝ)) := by gcongr
      _ = 6*(P : ℝ)^3*(A : ℝ)^2*H/√(m : ℝ) := by ring
      _ ≤ _ := by gcongr
  have main : (3 : ℝ)*(3/2*(A : ℝ)*X)*(a.pullback : ℝ) ≤
       (369/2)*(P : ℝ)^5*(A : ℝ)^2*H/√(m : ℝ) := by
    have bp : (0 : ℝ) ≤ a.pullback := by
      change (0 : ℝ) ≤ (((R : ℚ)*ρ^2+(5/4*I)^2/R : ℚ) : ℝ)
      positivity
    calc
      _ ≤ 3*(3/2*(A : ℝ)*P)*(41*(P : ℝ)^4*(A : ℝ)*H/√(m : ℝ)) := by
        exact mul_le_mul (by gcongr) bnd bp (by positivity)
      _ = _ := by ring
  refine ⟨R₂, ?_, lp, iPos, ρPos, ?_, rL, wide', ?_⟩
  · obtain ⟨j,hj⟩ := Apow
    obtain ⟨l,hl⟩ := wp
    exact ⟨j+l, by change ((((A * binaryAspectMultiplier m : ℕ) : ℚ) : ℝ)) = _; rw [Nat.cast_mul, Rat.cast_mul, hj,hl,zpow_add₀ (by norm_num)]⟩
  · exact (mul_le_mul_of_nonneg_right (by nlinarith only [pR, mul_nonneg (show 0 ≤ (P : ℝ)-1 by linarith) (Nat.cast_nonneg P)]) (Real.sqrt_nonneg _)).trans iL
  · push_cast
    change _ ≤ 200*(P : ℝ)^5*(A : ℝ)^2*H/√(m : ℝ)
    refine (add_le_add aux main).trans ?_
    calc
      _ = (6+369/2)*((P : ℝ)^5*(A : ℝ)^2*H/√(m : ℝ)) := by ring
      _ ≤ 200*((P : ℝ)^5*(A : ℝ)^2*H/√(m : ℝ)) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = _ := by ring

end SubexponentialFiltration
