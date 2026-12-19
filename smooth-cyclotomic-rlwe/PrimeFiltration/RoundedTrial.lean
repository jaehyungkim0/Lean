import PrimeFiltration.QuadraticSketch
import PrimeFiltration.PeriodReset

/-! Round the signed trial itself, with an explicit loss in the simultaneous
finite-net error. -/

namespace PrimeFiltration.OneField
open QL QL.Descent Module Matrix Finset Real ProbabilityTheory
open scoped MatrixOrder

/-- Mesh the raw coefficient arrays after summing the signs. -/
def roundedTrial {r : ℕ} (p s Q : ℕ) (data : List ((Fin 2 → ℚ) × (Fin r → Fin 2 → ℚ)))
    (bits : Fin s → Fin (periodFactors p data).length → Bool) (i : Fin s) (j : Fin r) : Fin 2 → ℚ :=
  roundedEntry Q (periodTrial p s data bits i j)

/-- Error of one complex evaluation; the input places are genuine embeddings. -/
theorem roundedValueError {p n r : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ F} {A : Fin n → Finset (ZMod p)}
    (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ F θ A) (v : Place F)
    (Q : ℕ) (hQ : 0 < Q) (u : Fin r → Fin n → ℚ) (z : Fin r → ℂ) :
    ‖complexValue (readFun θ v fun j => roundedEntry Q (u j)) z - complexValue (readFun θ v u) z‖ ≤
      (p/(2*(Q:ℝ)))*(∑ j, ‖z j‖) := by
  rw [← Pi.sub_apply, ← map_sub, complexValue_apply, dotProduct, Finset.mul_sum]
  apply (norm_sum_le ..).trans
  apply sum_le_sum
  intro j _
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  change ‖((readFun θ v (fun j => roundedEntry Q (u j)) j - readFun θ v u j : ℝ):ℂ)‖ ≤ _
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact entryMeshError hz pres v Q hQ _

private theorem productError (a b c e : ℂ) {d H : ℝ} (ha : ‖a-c‖ ≤ d) (hb : ‖b-e‖ ≤ d)
    (hc : ‖c‖ ≤ H) (he : ‖e‖ ≤ H) :
    ‖a*b-c*e‖ ≤ d*(2*H+d) := by
  have hd := (norm_nonneg _).trans ha
  have hH := (norm_nonneg _).trans hc
  have ba : ‖b‖ ≤ H+d := (norm_le_insert' b e).trans (add_le_add he hb)
  rw [show a*b-c*e = (a-c)*b + c*(b-e) by ring]
  calc
    _ ≤ ‖(a-c)*b‖ + ‖c*(b-e)‖ := norm_add_le .. 
    _ ≤ d*(H+d) + H*d := by simp only [norm_mul]; gcongr
    _ = _ := by ring

private theorem meanError {r s : ℕ} (raw out : Fin s → Fin r → ℝ)
    (z w : Fin r → ℂ) (e : ℝ) (he : 0 ≤ e)
    (each : ∀ i, ‖complexValue (out i) z * complexValue (out i) w -
      complexValue (raw i) z * complexValue (raw i) w‖ ≤ e) :
    ‖complexBilin ((s:ℝ)⁻¹ • ∑ i, (sqf (out i) - sqf (raw i))) z w‖ ≤ e := by
  rw [map_smul, map_sum, Pi.smul_apply, Pi.smul_apply, Finset.sum_apply, Finset.sum_apply, norm_smul,
    norm_inv, Real.norm_natCast]
  apply inv_mul_le_of_le_mul₀ s.cast_nonneg he
  apply (norm_sum_le ..).trans
  have hz := sum_le_card_nsmul (univ : Finset (Fin s))
    (fun i => ‖complexValue (out i) z * complexValue (out i) w -
      complexValue (raw i) z * complexValue (raw i) w‖) e (fun i _ => each i)
  simpa [sqf] using hz

theorem sketchEvent_round {V : Type} {r s : ℕ} {B : V → Matrix (Fin r) (Fin r) ℝ}
    {Z : V → Finset (Fin r → ℂ)} {pairs : V → Finset ((Fin r → ℂ) × (Fin r → ℂ))}
    {raw out : V → Fin s → Fin r → ℝ} {H d tol : ℝ} (hH : 0 ≤ H) (hd : 0 ≤ d)
    (included : ∀ v, ∀ zw ∈ pairs v, zw.1 ∈ Z v ∧ zw.2 ∈ Z v)
    (diff : ∀ v i, ∀ z ∈ Z v, ‖complexValue (out v i) z - complexValue (raw v i) z‖ ≤ d)
    (good : SketchEvent B Z pairs (H^2) tol raw) :
    SketchEvent B Z pairs ((H+d)^2) (tol + d*(2*H+d)) out := by
  have bound v i z hz : ‖complexValue (raw v i) z‖ ≤ H :=
    le_of_sq_le_sq (good.1 v i z hz) hH
  constructor
  · intro v i z hz
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_le_insert' _ _).trans
      (add_le_add (bound v i z hz) (diff v i z hz))) _
  · intro v zw hzw
    obtain ⟨hz, hw⟩ := included v zw hzw
    have e := meanError (raw v) (out v) zw.1 zw.2 (d*(2*H+d)) (by positivity)
      (fun i => productError _ _ _ _ (diff v i _ hz) (diff v i _ hw) (bound v i _ hz) (bound v i _ hw))
    rw [Finset.sum_sub_distrib, smul_sub] at e
    have split : (s:ℝ)⁻¹ • ∑ i, sqf (out v i) - B v =
      ((s:ℝ)⁻¹ • ∑ i, sqf (raw v i) - B v) +
      ((s:ℝ)⁻¹ • ∑ i, sqf (out v i) - (s:ℝ)⁻¹ • ∑ i, sqf (raw v i)) := by abel
    rw [split, map_add, Pi.add_apply, Pi.add_apply]
    exact (norm_add_le ..).trans (add_le_add (good.2 v zw hzw) e)

/-- Probability transfer from the implemented exact-coefficient trial to
its bounded-mesh output, using the same random bits in both. -/
theorem roundedTrial_failure {p r s : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin 2) ℚ F} {A : Fin 2 → Finset (ZMod p)} {V : Type} [Fintype V]
    (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ F θ A)
    (places : V → Place F) (data : List ((Fin 2 → ℚ) × (Fin r → Fin 2 → ℚ)))
    (Q : ℕ) (hQ : 0 < Q) (Z : V → Finset (Fin r → ℂ))
    (pairs : V → Finset ((Fin r → ℂ) × (Fin r → ℂ)))
    (included : ∀ v, ∀ zw ∈ pairs v, zw.1 ∈ Z v ∧ zw.2 ∈ Z v)
    (H d tol : ℝ) (hH : 0 ≤ H) (hd : 0 ≤ d)
    (mesh : ∀ v, ∀ z ∈ Z v, (p/(2*(Q:ℝ)))*(∑ j, ‖z j‖) ≤ d)
    (raw : (PMF.uniformOfFintype (Fin s → Fin (periodFactors p data).length → Bool)).prob {bits |
      ¬ SketchEvent (fun v => pivotSum θ (places v) data) Z pairs (H^2) tol
        (fun v i => readFun θ (places v) (periodTrial p s data bits i))} ≤ 1/2) :
    (PMF.uniformOfFintype (Fin s → Fin (periodFactors p data).length → Bool)).prob {bits |
      ¬ SketchEvent (fun v => pivotSum θ (places v) data) Z pairs ((H+d)^2) (tol+d*(2*H+d))
        (fun v i => readFun θ (places v) (roundedTrial p s Q data bits i))} ≤ 1/2 := by
  refine le_trans (b := _) ?_ raw
  apply PMF.pr_mono
  intro bits bad good
  exact bad (sketchEvent_round hH hd included (fun v i z mem =>
    (roundedValueError hz pres (places v) Q hQ (periodTrial p s data bits i) z).trans (mesh v z mem)) good)

/-- Rounded trial directly from the period coefficients of a positive diagonalization. -/
theorem quadraticProjection_failure {p r s m : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin 2) ℚ F} {A : Fin 2 → Finset (ZMod p)} {V : Type} [Fintype V]
    (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ F θ A)
    (places : V → Place F) (data : List ((Fin 2 → ℚ) × (Fin r → Fin 2 → ℚ)))
    (posPivots : ∀ t ∈ data, 0 < (periodMulMatrix p t.1).trace ∧ 0 < (periodMulMatrix p t.1).det)
    (T : V → Matrix (Fin r) (Fin r) ℝ) {b ε : ℝ} (hb : 0 < b)
    (upper : ∀ v, pivotSum θ (places v) data ≤ b • T v) (hε : 0 < ε) (hε4 : ε ≤ 4) (hs : 0 < s)
    (Z : V → Finset (Fin r → ℂ)) (pairs : V → Finset ((Fin r → ℂ) × (Fin r → ℂ)))
    (num : ∀ v, (Z v).card ≤ m) (num₂ : ∀ v, (pairs v).card ≤ m)
    (unit : ∀ v, ∀ z ∈ Z v, hermitianProduct (T v) z = 1)
    (unit₂ : ∀ v, ∀ z ∈ pairs v, hermitianProduct (T v) z.1 = 1 ∧ hermitianProduct (T v) z.2 = 1)
    (enough : 32*Real.log (16*(Fintype.card V + 1 : ℝ)*(m+1)) ≤ ε^2*s)
    (Q : ℕ) (hQ : 0 < Q) (d : ℝ) (hd : 0 ≤ d)
    (included : ∀ v, ∀ zw ∈ pairs v, zw.1 ∈ Z v ∧ zw.2 ∈ Z v)
    (mesh : ∀ v, ∀ z ∈ Z v, (p/(2*(Q:ℝ)))*(∑ j, ‖z j‖) ≤ d)
    : let H := Real.sqrt (4*b*Real.log (8*(Fintype.card V + 1 : ℝ)*(m+1)*(s+1)))
      (PMF.uniformOfFintype (Fin s → Fin (periodFactors p data).length → Bool)).prob {bits |
        ¬ SketchEvent (fun v => pivotSum θ (places v) data) Z pairs ((H+d)^2)
          (Real.sqrt 2*ε*b+d*(2*H+d))
          (fun v i => readFun θ (places v) (roundedTrial p s Q data bits i))} ≤ 1/2 := by
  let a : ℝ := 8*(Fintype.card V + 1 : ℝ)*(m+1)*(s+1)
  have big : 1 ≤ a := by
    dsimp [a]; nlinarith only [show (0:ℝ) ≤ Fintype.card V by positivity,
      show (0:ℝ) ≤ m by positivity, show (0:ℝ) ≤ s by positivity,
      show (0:ℝ) ≤ (Fintype.card V:ℝ)*m by positivity, show (0:ℝ) ≤ (Fintype.card V:ℝ)*s by positivity,
      show (0:ℝ) ≤ (m:ℝ)*s by positivity, show (0:ℝ) ≤ (Fintype.card V:ℝ)*m*s by positivity]
  have pos : 0 ≤ 4*b*log a := mul_nonneg (by positivity) (Real.log_nonneg big)
  apply roundedTrial_failure hz pres places data Q hQ Z pairs included (√(4*b*log a)) d
    (√2*ε*b) (Real.sqrt_nonneg _) hd mesh
  rw [Real.sq_sqrt pos]
  exact periodTrial_failure hz pres places data posPivots T hb upper hε hε4 hs Z pairs num num₂ unit unit₂ enough

end PrimeFiltration.OneField
