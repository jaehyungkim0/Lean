import PrimeFiltration.QuadraticPivot
import QL.P01.DescentSetup.Signs

/-! Simultaneous random signs on rational period coordinates. The finite
sets in the theorem serve only in the proof of the success bound. -/

namespace PrimeFiltration.OneField

open QL QL.Descent Module Finset Real ProbabilityTheory
open scoped MatrixOrder

/-- s independent rows of signs applied to the same L encoded functionals.
The same signs in a row are used in all embeddings. -/
def signedRows {n r L s : ℕ} (f : Fin L → Fin r → Fin n → ℚ) (bits : Fin s → Fin L → Bool) :
    Fin s → Fin r → Fin n → ℚ :=
  fun i j k => ∑ l, if bits i l then f l j k else -(f l j k)

noncomputable def readFun {n r : ℕ} {E : Type} [Field E] [NumberField E]
    (θ : Basis (Fin n) ℚ E) (v : Place E) (f : Fin r → Fin n → ℚ) : Fin r → ℝ :=
  fun j => v (θ.equivFun.symm (f j))

private theorem read_signedRows {n r L s : ℕ} {E : Type} [Field E] [NumberField E]
    (θ : Basis (Fin n) ℚ E) (v : Place E) (f : Fin L → Fin r → Fin n → ℚ)
    (bits : Fin s → Fin L → Bool) (i : Fin s) :
    readFun θ v (signedRows f bits i) = signedFun (fun l => readFun θ v (f l)) (bits i) := by
  funext j
  have eq : signedRows f bits i j = ∑ l, if bits i l then f l j else -(f l j) := by
    ext k
    simp only [signedRows, Finset.sum_apply]
    apply sum_congr rfl
    intro l _
    cases bits i l <;> rfl
  simp only [readFun, eq, map_sum, signedFun, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  apply sum_congr rfl
  intro l _
  cases bits i l <;> simp [sgn]

/-- The event guaranteed by the concentration bound: small functional
evaluations and small covariance error on every vector or pair in the nets. -/
def SketchEvent {V : Type} {r s : ℕ} (B : V → Matrix (Fin r) (Fin r) ℝ) (Z : V → Finset (Fin r → ℂ))
    (pairs : V → Finset ((Fin r → ℂ) × (Fin r → ℂ))) (cap tol : ℝ)
    (rows : V → Fin s → Fin r → ℝ) : Prop :=
  (∀ v i, ∀ z ∈ Z v, ‖complexValue (rows v i) z‖^2 ≤ cap) ∧
    ∀ v, ∀ z ∈ pairs v, ‖complexBilin ((s : ℝ)⁻¹ • ∑ i, sqf (rows v i) - B v) z.1 z.2‖ ≤ tol

/-- For an encoded exact sum of squares, the random-sign program on its
rational coefficients passes the simultaneous finite-net estimates with
probability at least one half. The input degree may be arbitrary. -/
theorem signedRows_failure {n r L s m : ℕ} {V E : Type} [Fintype V] [Field E] [NumberField E]
    (θ : Basis (Fin n) ℚ E) (places : V → Place E) (f : Fin L → Fin r → Fin n → ℚ)
    (T B : V → Matrix (Fin r) (Fin r) ℝ) {b ε : ℝ} (hb : 0 < b)
    (squares : ∀ v, ∑ l, sqf (readFun θ (places v) (f l)) = B v)
    (upper : ∀ v, B v ≤ b • T v) (hε : 0 < ε) (hε4 : ε ≤ 4) (hs : 0 < s)
    (Z : V → Finset (Fin r → ℂ)) (pairs : V → Finset ((Fin r → ℂ) × (Fin r → ℂ)))
    (num : ∀ v, (Z v).card ≤ m) (num₂ : ∀ v, (pairs v).card ≤ m)
    (unit : ∀ v, ∀ z ∈ Z v, hermitianProduct (T v) z = 1)
    (unit₂ : ∀ v, ∀ z ∈ pairs v, hermitianProduct (T v) z.1 = 1 ∧ hermitianProduct (T v) z.2 = 1)
    (enough : 32*log (16*(Fintype.card V + 1 : ℝ)*(m+1)) ≤ ε^2*s) :
    let cap := 4*b*log (8*(Fintype.card V + 1 : ℝ)*(m+1)*(s+1))
    (PMF.uniformOfFintype (Fin s → Fin L → Bool)).prob {bits |
      ¬ SketchEvent B Z pairs cap (√2*ε*b) (fun v i => readFun θ (places v) (signedRows f bits i))} ≤ 1/2 := by
  let v : ℝ := Fintype.card V
  let a : ℝ := 8*(v+1)*(m+1)*(s+1)
  let d : ℝ := 16*(v+1)*(m+1)
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have ha : 0 < a := by dsimp [a]; positivity
  have hd : 0 < d := by dsimp [d]; positivity
  have hbig := pr_signedFun_bad (u := fun w l => readFun θ (places w) (f l)) hb
    (fun w => (squares w).le.trans (upper w)) hε hε4 hs num num₂ unit unit₂ (4*b*log a)
  simp_rw [squares] at hbig
  simp only [read_signedRows]
  refine hbig.trans ?_
  have cap : exp (-(4*b*log a)/(4*b)) = a⁻¹ := by
    rw [show -(4*b*log a)/(4*b) = -log a by field_simp, exp_neg, exp_log ha]
  have tail : exp (-(ε^2*s)/32) ≤ d⁻¹ := by
    rw [← exp_log hd, ← exp_neg]
    apply exp_le_exp.mpr
    change 32*log d ≤ _ at enough
    linarith
  rw [cap]
  change 2*v*m*s*a⁻¹ + 4*v*m*exp _ ≤ _
  have first : 2*v*m*s*a⁻¹ ≤ 1/4 := by
    rw [← div_eq_mul_inv, div_le_iff₀ ha]
    dsimp [a]
    nlinarith only [hv, (show (0:ℝ) ≤ m by positivity), (show (0:ℝ) ≤ s by positivity),
      mul_nonneg hv (show (0:ℝ) ≤ m by positivity), mul_nonneg hv (show (0:ℝ) ≤ s by positivity),
      mul_nonneg (show (0:ℝ) ≤ m by positivity) (show (0:ℝ) ≤ s by positivity)]
  have second : 4*v*m*d⁻¹ ≤ 1/4 := by
    rw [← div_eq_mul_inv, div_le_iff₀ hd]
    dsimp [d]
    nlinarith only [hv, (show (0:ℝ) ≤ m by positivity)]
  have small := mul_le_mul_of_nonneg_left tail (by positivity : (0:ℝ) ≤ 4*v*m)
  linarith

end PrimeFiltration.OneField
