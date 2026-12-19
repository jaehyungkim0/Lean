import PrimeFiltration.PeriodLineScale
import QL.P01.Major.Basic
import QL.P01.Form.Integral

namespace PrimeFiltration.RankOne
open QL QL.P01 Module NumberField Matrix Finset
open scoped MatrixOrder

variable {p n : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin (n+1)) ℚ F} {A : Fin (n+1) → Finset (ZMod p)} [IsTotallyReal F]

/-- The arbitrary-degree LLL seed provides an integral form with a
controlled scale. Its degree-dependent additive loss is for a later
tensor-power step to absorb. -/
theorem periodLineSeed_spec (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ F θ A)
    (size : ∀ i, (A i).card = finrank F K) (h : Fin (n+1) → ℚ)
    (C : Matrix (Fin (n+1)) (Fin (n+1)) ℚ) (U : HermitianLattice F (Fin 1))
    (carrier : ∀ y, y ∈ U.carrierModule ↔ ∀ i,
      y i ∈ Submodule.span ℤ (Set.range fun j => θ.equivFun.symm (C j)))
    (metric : U.metric.Over (formMatrix (θ.equivFun.symm h))) (rank : U.rank = 1) :
    let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
    let ans := periodLineSeed p T h C
    let φ := formMatrix (θ.equivFun.symm ans.1)
    U.IsIntegralForm φ ∧ 0 < ans.2 ∧
      (∀ v : Place F, U.IsAtMostAt v (φ.map v) ((ans.2 : ℝ) • U.metric.gram v)) ∧
      Real.log (ans.2 : ℝ) ≤ 2*U.deg + (n+1 : ℕ) * Real.log 2 + 2*Real.log p := by
  let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
  let G := periodLineGram T h C
  let z := periodLineFirst G
  let H := θ.equivFun.symm h
  let y := θ.equivFun.symm (Cᵀ *ᵥ periodLineWeights G z)
  let q := (fun i => (z i : ℚ)) ⬝ᵥ periodLineWeights G z
  let ans := periodLineSeed p T h C
  have pos : G.PosDef := periodLineGram_pos hz pres size h C U carrier metric rank
  have nz := pos.det_pos.ne'
  obtain ⟨hq,short⟩ := periodLineFirst_short G pos
  obtain ⟨form, trace⟩ := periodLineFinish_spec hz pres size h C z nz
  have form : θ.equivFun.symm ans.1 = ((p : F) * (H*y))^2 := form
  have trace : Algebra.trace ℚ F (H*y^2) = q := trace
  have scl : ans.2 = (p : ℚ)^2*q := rfl
  have qpos : (0 : ℚ) < q := hq
  have ymin : y ≠ 0 := by
    intro eq
    rw [eq, zero_pow (by decide), mul_zero, map_zero] at trace
    exact qpos.ne trace
  have pp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have Hpos (v : Place F) : 0 < v H := by
    have e := (U.metric.posDef v).diag_pos (i := 0)
    rwa [metric v] at e
  have val (v : Place F) : v (θ.equivFun.symm ans.1) = ((p : ℝ)*(v H*v y))^2 := by
    rw [form, map_pow, map_mul, map_natCast, map_mul]
  have point (v : Place F) : v H*(v y)^2 ≤ (q : ℝ) := by
    rw [← trace, QL.trace_eq_sum, ← map_pow, ← map_mul]
    apply single_le_sum (s := univ) (f := fun w : Place F => w (H*y^2)) _ (mem_univ v)
    intro w _
    rw [map_mul, map_pow]
    exact mul_nonneg (Hpos w).le (sq_nonneg _)
  let a := H*y
  have traceInt (t : Fin 1 → F) (ht : t ∈ U.carrierModule) :
      IsIntegral ℤ (Algebra.trace ℚ F (a * t 0)) := by
    have mem := (carrier t).mp ht 0
    generalize eq : t 0 = s at mem ⊢
    clear eq
    induction mem using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨i,rfl⟩ := hv
      exact (periodLineWeights_eq hz pres size h C z i nz) ▸ isIntegral_intCast _
    | zero => simpa only [mul_zero, map_zero] using (isIntegral_zero : IsIntegral ℤ (0 : ℚ))
    | add b c _ _ hb hc => simpa only [mul_add, map_add] using hb.add hc
    | smul k b _ hb =>
      rw [mul_smul_comm, map_zsmul, zsmul_eq_mul]
      exact ((isIntegral_intCast k : IsIntegral ℤ (k : ℚ)).mul hb)
  have integral (t : Fin 1 → F) (ht : t ∈ U.carrierModule) : IsIntegral ℤ ((p : F)*(a*t 0)) := by
    apply clearIntermediateTraceDual hz
    intro u hu
    have mem := U.carrierModule.smul_mem (⟨u,hu⟩ : NumberField.RingOfIntegers F) ht
    convert traceInt _ mem using 2
    change (a*t 0)*u = a*(u*t 0)
    ring
  change U.IsIntegralForm (formMatrix (θ.equivFun.symm ans.1)) ∧ 0 < ans.2 ∧ _ ∧ _
  refine ⟨⟨rfl, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro t ht u hu
    simp only [formMatrix, dotProduct, mulVec, Fin.sum_univ_one, form]
    have product := (integral t ht).mul (integral u hu)
    rw [show (F.algebra' : Algebra ℤ F) = Ring.toIntAlgebra F from Subsingleton.elim _ _] at product
    convert product using 1
    dsimp only [a]
    ring
  · intro v t _ tne
    have nz : t 0 ≠ 0 := fun e => tne (funext fun i => Subsingleton.elim i 0 ▸ e)
    have yn : v y ≠ 0 := (map_ne_zero v).mpr ymin
    simp only [formMatrix, Matrix.map_apply, dotProduct, mulVec, Fin.sum_univ_one, val]
    nlinarith [mul_pos (sq_pos_of_ne_zero nz) (sq_pos_of_ne_zero (mul_ne_zero pp.ne' (mul_ne_zero (Hpos v).ne' yn)))]
  · rw [scl]
    exact mul_pos (by positivity [Fact.out (p := p.Prime).pos]) qpos
  · intro v t _
    simp only [formMatrix, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, dotProduct, mulVec,
      Fin.sum_univ_one, metric v]
    change t 0 * (v (θ.equivFun.symm ans.1) * t 0) ≤ t 0 * (((ans.2 : ℝ) * v H) * t 0)
    rw [val, scl, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast]
    nlinarith only [mul_le_mul_of_nonneg_left (point v)
      (show 0 ≤ (t 0)^2*(p:ℝ)^2*v H by exact mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (Hpos v).le)]
  · have big : q^(n+1) ≤ (2 : ℚ)^((n+1)*(n+1)) / G.det := by
      refine short.trans (div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num) ?_) pos.det_pos.le)
      exact (Nat.div_le_self ..).trans (Nat.mul_le_mul_left _ (Nat.le_succ _))
    rw [scl, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast]
    exact periodLineScale_le hz pres size h C U carrier metric rank q qpos big

end PrimeFiltration.RankOne
