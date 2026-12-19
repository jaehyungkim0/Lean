import PrimeFiltration.PeriodImprovementPositiveLine
import PrimeFiltration.PeriodImprovementLineBounds
import PrimeFiltration.PeriodImprovementCut

namespace PrimeFiltration.OneField

open QL QL.Descent QL.RankTwo Matrix NumberField Module

variable {E J U V α : Type} {τ : α → Type} [Field E] [NumberField E]
    [Fintype J] [Fintype U] [Fintype V] [Fintype α] [LinearOrder α] [OrderBot α]
    [DecidableEq J] [DecidableEq U] [∀ a, Fintype (τ a)] [IsTotallyReal E]
    {C : Calculus E J U V α τ} {q G : Matrix J J E} {χ : J → E}

omit [Fintype V] [Fintype α] [DecidableEq U] [IsTotallyReal E] in
theorem periodImprovementLinePositive {Θ : ℕ} (hΘ : 0 < Θ) {s : ℚ} (hs : 0 < s)
    (quadric : PeriodQuadricResult C Θ (periodQuadricLevel Θ s) (periodQuadricCenterScale Θ s) χ q G) :
    TotPos (q + (periodImprovementLineCorrection Θ : E) • sqf χ) := by
  obtain ⟨_,le,_,_,_,_⟩ := periodImprovementLineBounds hΘ hs
  obtain ⟨_,_,Ipos,_,_,_⟩ := periodQuadricScales_spec hΘ hs
  have mu : 0 < periodQuadricRoot Θ s := pos_of_mul_pos_right Ipos (by positivity)
  have h := quadric.positive
  have corr : (periodQuadricLevel Θ s : E) • sqf (periodQuadricPsi (periodQuadricCenterScale Θ s) χ) =
      ((1/((Θ : ℚ)^12)^2 : ℚ) : E) • sqf χ :=
    periodQuadricChiSq_eq Θ hΘ mu rfl χ
  rw [corr] at h
  exact (periodCorrectedForm_mono le).totPos h

set_option maxHeartbeats 2200000 in
/-- An accepted plane line preserves every positive line for the amended
quadric. Those positive lines also meet the original degree threshold. -/
theorem periodImprovementLine_preserves_of_base {Θ : ℕ} (base : Matrix J J E) (valid : C.Valid)
    {s : ℚ} (hs : 0 < s) (large : 264 ≤ Θ)
    (quadric : PeriodQuadricResult C Θ (periodQuadricLevel Θ s) (periodQuadricCenterScale Θ s) χ q G)
    {ξ y : J → E} (hξ : ξ ∈ dualModule C.L.carrierModule) (hy : y ≠ 0)
    (hdeg : 0 < (Metric.ofE _ (periodImprovementLinePositive (by omega : 0 < Θ) hs quadric)).degree
      (C.L.line y).1)
    (small : AbsLe (C.lift₀ (circ base χ ξ))
      (((((Θ : ℚ)*periodQuadricRoot Θ s) : ℚ) : E) • C.L'.T))
    (plane' : RankTwo.Query E) (rEq : plane'.r = (Θ : ℚ)^11) (xEq : plane'.x = (Θ : ℚ)^4)
    (near : TotLe (((2/3 : ℚ) : E) • RankTwo.gram ((Θ : ℚ)^11) (ξ ⬝ᵥ axis base χ))
      plane'.gram)
    (z : E) (ok : plane'.IsLine (Submodule.span E {![z, 1]})) :
    C.Pure y ∧ Real.log (periodQuadricMass Θ s : ℝ) < 2*C.L.metric.degree (C.L.line y).1 ∧
      (ξ-z • χ) ⬝ᵥ y = 0 := by
  let T := (Θ : ℚ)
  let R := T^11
  let lam := periodQuadricLevel Θ s
  let I := periodQuadricCenterScale Θ s
  let μ := periodQuadricRoot Θ s
  let b := 3*R*T^2*lam
  let d := periodImprovementLineCorrection Θ
  let a := d*I^2/2
  let c : ℚ := 1/(T^12)^2
  let t := ξ ⬝ᵥ axis base χ
  let L := Submodule.span E {![z, 1]}
  let P := plane (show 0 < R from pow_pos (Nat.cast_pos.2 (by omega : 0 < Θ)) 11) t
  let W := P.saturatedCut L
  let Y := C.L.line y
  have hΘ : 0 < Θ := by omega
  have hr : 0 < R := pow_pos (Nat.cast_pos.2 hΘ) 11
  have oneΘ : (1 : ℚ) ≤ Θ := by exact_mod_cast (Nat.succ_le_iff.2 hΘ)
  obtain ⟨massPos,_,Ipos,_,_,_⟩ := periodQuadricScales_spec hΘ hs
  obtain ⟨dpos,c_le,apos,bpos,aEq,mass⟩ := periodImprovementLineBounds hΘ hs
  obtain ⟨ypos,_,_,_,norm,_⟩ := periodImprovementFormBounds (a₀ := 1) hs large le_rfl oneΘ
  have mu : 0 < μ := pos_of_mul_pos_right ypos (Nat.cast_nonneg Θ)
  have corr : (lam : E) • sqf (periodQuadricPsi I χ) = (c : E) • sqf χ :=
    periodQuadricChiSq_eq Θ hΘ mu rfl χ
  have ⟨pure,degree⟩ := periodImprovementPositiveLine_spec valid quadric Ipos dpos c_le corr
    (Metric.over_ofE _ _) hy hdeg
  change Real.log (((d : ℝ)*(I : ℝ)^2)/2)/2 < C.L.metric.degree Y.1 at degree
  have aReal : (a : ℝ) = (d : ℝ)*(I : ℝ)^2/2 := by dsimp [a]; push_cast; rfl
  rw [← aReal] at degree
  have omegaBound : Real.log (periodQuadricMass Θ s : ℝ) < 2*C.L.metric.degree Y.1 := by
    have logMass := Real.log_le_log (Rat.cast_pos.2 massPos) (Rat.cast_le.2 mass)
    linarith
  have x_pos : (0 : ℝ) < plane'.x := by exact_mod_cast (zero_lt_one.trans_le plane'.one_le_x)
  have aEqReal : (a : ℝ) = (b : ℝ)*(3/2)/(plane'.x : ℝ) := by
    rw [xEq]
    simpa only [a, b, R, T, d, I, lam, Rat.cast_div, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast, Rat.cast_ofNat] using
      congrArg ((↑) : ℚ → ℝ) aEq
  have logA : Real.log (a : ℝ) = Real.log (b : ℝ) + Real.log (3/2) - 2*plane'.kappa := by
    have bp : (0 : ℝ) < b := Rat.cast_pos.2 bpos
    rw [aEqReal, Real.log_div (mul_ne_zero bp.ne' (by norm_num : (3/2 : ℝ) ≠ 0)) x_pos.ne',
      Real.log_mul (Rat.cast_pos.2 bpos).ne' (by norm_num), RankTwo.Query.kappa]
    ring
  have near' : TotLe (((2/3 : ℚ) : E) • RankTwo.gram R t) (RankTwo.gram R plane'.t) := by
    change TotLe _ (RankTwo.gram plane'.r plane'.t) at near
    rwa [rEq] at near
  have degTransfer : plane'.lat.metric.degree (plane'.lat.intersection L) ≤
      P.metric.degree W.1 + Real.log (3/2)/2 := by
    have bound := periodPlaneDegree_transfer hr near' ok.finrank_eq
    have pEq : plane'.lat = plane hr plane'.t := by unfold Query.lat; congr
    rw [pEq]
    exact bound
  have strict : Real.log (b : ℝ)/2 < C.L.metric.degree Y.1 + P.metric.degree W.1 := by
    rw [logA] at degree
    linarith [ok.lt_deg.trans_le degTransfer]
  have rankY : moduleRank Y.1 = 1 := C.L.rk_line (C.L.mem_span y) hy
  have rankW : moduleRank W.1 = 1 := (P.rk_saturatedCut _).trans ok.finrank_eq
  have eta_bound : ∀ v, supFun (C.L.P v) (atPlace v (ξ-t • χ)) ≤ (T*μ : ℚ) :=
    valid.supFun_le small
  have chi_bound : ∀ v, supFun (C.L.P v) (atPlace v χ) ≤ ((5/4 : ℚ)*I : ℚ) := by
    intro v
    simpa only [Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat] using quadric.sup_le v
  have image : imageUnder (periodPlaneMap ξ χ) Y.1 ≤ W.1 := by
    by_contra hn
    exact strict.not_ge (periodPlanePullbackLine_degrees hr ypos norm hξ quadric.functional eta_bound chi_bound
      rankY (valid.spannedByReal hy (valid.flag_of_pure y hy pure)) rankW hn)
  have mem : periodPlaneMap ξ χ *ᵥ y ∈ L := by
    obtain ⟨k, hk, hky⟩ := exists_nsmul_mem (C.L.mem_span y)
    rw [← L.smul_mem_iff (Nat.cast_ne_zero.2 hk : (k : E) ≠ 0), ← mulVec_smul]
    have w := image ⟨_, ⟨hky, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self y)⟩, rfl⟩
    exact w.2
  exact ⟨pure, omegaBound, (periodPlaneMap_span_iff ξ χ y z).1 mem⟩

set_option maxHeartbeats 2200000 in
/-- An accepted plane line preserves every positive line for the amended
quadric. Those positive lines also meet the original degree threshold. -/
theorem periodImprovementLine_preserves {p Θ : ℕ} (valid : C.Valid)
    {s : ℚ} (hs : 0 < s) (large : 264 ≤ Θ)
    (quadric : PeriodQuadricResult C Θ (periodQuadricLevel Θ s) (periodQuadricCenterScale Θ s) χ q G)
    {ξ y : J → E} (hξ : ξ ∈ dualModule C.L.carrierModule) (hy : y ≠ 0)
    (hdeg : 0 < (Metric.ofE _ (periodImprovementLinePositive (by omega : 0 < Θ) hs quadric)).degree
      (C.L.line y).1)
    (small : AbsLe (C.lift₀ (circ (periodShearBase p G) χ ξ))
      (((((Θ : ℚ)*periodQuadricRoot Θ s) : ℚ) : E) • C.L'.T))
    (plane' : RankTwo.Query E) (rEq : plane'.r = (Θ : ℚ)^11) (xEq : plane'.x = (Θ : ℚ)^4)
    (near : TotLe (((2/3 : ℚ) : E) • RankTwo.gram ((Θ : ℚ)^11) (ξ ⬝ᵥ axis (periodShearBase p G) χ))
      plane'.gram)
    (z : E) (ok : plane'.IsLine (Submodule.span E {![z, 1]})) :
    C.Pure y ∧ Real.log (periodQuadricMass Θ s : ℝ) < 2*C.L.metric.degree (C.L.line y).1 ∧
      (ξ-z • χ) ⬝ᵥ y = 0 := by
  exact periodImprovementLine_preserves_of_base (periodShearBase p G) valid hs large quadric
    hξ hy hdeg small plane' rEq xEq near z ok

end PrimeFiltration.OneField
