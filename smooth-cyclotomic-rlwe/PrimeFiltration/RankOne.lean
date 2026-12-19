import PrimeFiltration.RankOneDegree
import PrimeFiltration.RankOneProgram

namespace PrimeFiltration.RankOne
open QL QL.P01 NumberField Matrix Module Finset

def formMatrix {F : Type} [Field F] (a : F) : Matrix (Fin 1) (Fin 1) F := fun _ _ => a

/-- Bounds for the rational scalar in a single binary reduction. -/
theorem first_short (G : MatQ) (pos : G.PosDef) :
    let z := first G
    let q := rats z ⬝ᵥ weights G z
    0 < q ∧ q^2 ≤ 2/G.det := by
  have inv : (inv2 G).PosDef := inv2_eq G ▸ pos.inv
  obtain ⟨nz,bound⟩ := lllRat_first (n := 1) inv
  have e : quadZ (inv2 G) (first G) = rats (first G) ⬝ᵥ weights G (first G) := by rfl
  constructor
  · rw [← e]; exact quadZ_pos inv nz
  · rw [← e]
    change quadZ (inv2 G) (lllRat (inv2 G) 0)^2 ≤ _
    simpa only [show ((1+1)*1/2 : ℕ) = 1 from rfl, pow_one, inv2_eq, det_nonsing_inv,
      Ring.inverse_eq_inv, div_eq_mul_inv] using bound

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin 2) ℚ F} {A : Fin 2 → Finset (ZMod p)} [IsTotallyReal F]

/-- Proposition 19.7 on a written real quadratic line. The only geometric
inputs are its valid presentation, encoding and rank. The scale loss is at
most log(2p²). In particular this applies for every determinant tensor power. -/
theorem initialize_spec (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ F θ A)
    (x : WrittenLattice 2 1) (U : HermitianLattice F (Fin 1))
    (enc : Presents θ x U) (rank : U.rank = 1) :
    let ans := initializeLine p x
    let φ := formMatrix (θ.equivFun.symm ans.1)
    U.IsIntegralForm φ ∧ 0 < ans.2 ∧
    (∀ v : Place F, U.IsAtMostAt v (φ.map v) ((ans.2:ℝ) • U.metric.gram v)) ∧
    Real.log (ans.2:ℝ) ≤ 2*U.metric.degree U.carrierModule + 2*Real.log p + Real.log 2 := by
  let h := x.2 0 0
  let C := idealRows x
  let G := gram p h C
  let z := first G
  let y := θ.equivFun.symm (coords C (weights G z))
  let H := θ.equivFun.symm h
  let q := rats z ⬝ᵥ weights G z
  have pos : G.PosDef := gram_pos hz pres x U enc rank
  have nz := pos.det_pos.ne'
  have short : 0 < q ∧ q^2 ≤ 2/G.det := first_short G pos
  have hscale : (initializeLine p x).2 = (p:ℚ)^2*q := rfl
  have trace : Algebra.trace ℚ F (H*y^2) = q := by
    have e := scale_decode hz pres h C z nz
    change (p:ℚ)^2*q = (p:ℚ)^2 * Algebra.trace ℚ F (H*y^2) at e
    exact (mul_left_cancel₀ (pow_ne_zero 2 (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)) e).symm
  have feq : θ.equivFun.symm (initializeLine p x).1 = ((p:F)*(H*y))^2 := form_decode hz pres h C z
  have yne : y ≠ 0 := by
    intro e; rw [e, zero_pow (by decide), mul_zero, map_zero] at trace; exact short.1.ne trace
  have Hpos (v : Place F) : 0 < v H := by
    have e := (U.metric.posDef v).diag_pos (i := 0)
    rwa [enc.2 v] at e
  have val (v : Place F) : v (θ.equivFun.symm (initializeLine p x).1) = ((p:ℝ)*(v H*v y))^2 := by
    rw [feq, map_pow, map_mul, map_natCast, map_mul]
  have pp : (0:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have leq (v : Place F) : v H*(v y)^2 ≤ (q:ℝ) := by
    rw [← trace, QL.trace_eq_sum, ← map_pow, ← map_mul]
    apply single_le_sum (s := univ) (f := fun w : Place F => w (H*y^2)) _ (mem_univ v)
    intro w _; rw [map_mul, map_pow]; exact mul_nonneg (Hpos w).le (sq_nonneg _)
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rfl
  · intro u hu v hv
    have e := form_values hz pres x U enc z nz u hu v hv
    rw [show (F.algebra' : Algebra ℤ F) = Ring.toIntAlgebra F from Subsingleton.elim _ _] at e
    simp only [formMatrix, dotProduct, mulVec, Fin.sum_univ_one]
    rw [mul_assoc] at e
    exact e
  · intro v t _ tne
    have tn : t 0 ≠ 0 := fun e => tne (funext fun i => Subsingleton.elim i 0 ▸ e)
    have yn : v y ≠ 0 := (map_ne_zero v).mpr yne
    simp only [formMatrix, Matrix.map_apply, dotProduct, mulVec, Fin.sum_univ_one, val]
    have hh := Hpos v
    nlinarith [mul_pos (sq_pos_of_ne_zero tn) (sq_pos_of_ne_zero (mul_ne_zero pp.ne' (mul_ne_zero hh.ne' yn)))]
  · rw [hscale]; exact mul_pos (by exact_mod_cast sq_pos_of_pos (Fact.out : p.Prime).pos) short.1
  · intro v t _
    simp only [formMatrix, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, dotProduct, mulVec,
      Fin.sum_univ_one, val, hscale, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast, enc.2 v]
    change t 0 * (((p:ℝ)*(v H * v y))^2 * t 0) ≤ t 0 * ((p^2*(q:ℝ)*v H)*t 0)
    nlinarith only [mul_le_mul_of_nonneg_left (leq v)
      (show 0 ≤ (t 0)^2*(p:ℝ)^2*v H by exact mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (Hpos v).le)]
  · rw [hscale, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast]
    exact degree_scale hz pres x U enc rank q short.1 short.2

end PrimeFiltration.RankOne
