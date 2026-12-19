import PrimeFiltration.PeriodTowerResetSize
import PrimeFiltration.PeriodImprovementPlaneLineSpec
import PrimeFiltration.PeriodImprovementPlaneForm
import QL.LinAlg.Form.Schwarz

namespace PrimeFiltration.OneField

open QL QL.RankTwo Matrix Module NumberField
open scoped MatrixOrder

variable {p n : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    [IsTotallyReal F] {θ : Basis (Fin n) ℚ F} {A : Fin n → Finset (ZMod p)}

theorem periodTowerCoordinate_abs_le (hz : IsPrimitiveRoot ζ p)
    (pres : IsPeriodPresentation ζ F θ A) (size : ∀ i, (A i).card = finrank F K)
    (s : F) {M : ℝ} (bounds : ∀ v : Place F, |v s| ≤ M)
    (i : Fin n) : |(θ.repr s i : ℝ)| ≤ 2*n*M := by
  have dim : finrank ℚ F = n := by rw [finrank_eq_card_basis θ,Fintype.card_fin]
  have n0 : (0 : ℝ) < n := Nat.cast_pos.2 (dim ▸ finrank_pos)
  have p0 : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have sizeLe : (finrank F K : ℝ) ≤ p := by
    have np : finrank ℚ K = p-1 := by
      rw [IsCyclotomicExtension.finrank (n := p) (K := ℚ) (L := K)
        (Polynomial.cyclotomic.irreducible_rat (Fact.out : p.Prime).pos),Nat.totient_prime Fact.out]
    have mle : finrank F K ≤ p := by
      have h := finrank_mul_finrank ℚ F K
      rw [np] at h
      exact (Nat.le_mul_of_pos_left _ finrank_pos).trans (h.le.trans (Nat.sub_le ..))
    exact_mod_cast mle
  have dual (v : Place F) : |v (θ.traceDual i)| ≤ 2 := by
    have e := congrArg v (presentedPeriodDual hz pres size i)
    simp only [map_mul, map_sub, map_natCast] at e
    have row : |v (θ i)| ≤ (p : ℝ) :=
      (Finset.single_le_sum (fun j _ => abs_nonneg (v (θ j))) (Finset.mem_univ i)).trans (periodRowBound hz pres v)
    have normN : |(finrank F K : ℝ)| ≤ (p : ℝ) := by
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
      exact sizeLe
    have le := (abs_sub _ _).trans (add_le_add row normN)
    rw [← e,abs_mul,abs_of_pos p0] at le
    exact le_of_mul_le_mul_left (by linarith) p0
  have coord : (θ.repr s i : ℝ) = (n : ℝ) * mean (fun v : Place F => v (θ.traceDual i * s)) := by
    have e := θ.traceDual.traceDual_repr_apply s i
    rw [θ.traceDual_traceDual, Algebra.traceForm_apply] at e
    rw [← tr_eq_mean, tr_apply, mul_comm (θ.traceDual i) s, ← e,dim]
    push_cast
    field_simp
  have mul (v : Place F) : |v (θ.traceDual i * s)| ≤ 2*M := by
    rw [map_mul,abs_mul]
    exact mul_le_mul (dual v) (bounds v) (abs_nonneg _) (by norm_num)
  rw [coord,abs_mul,abs_of_pos n0]
  have top : mean (fun v : Place F => v (θ.traceDual i * s)) ≤ 2*M :=
    mean_le_of_le fun v => (le_abs_self _).trans (mul v)
  have bot : -(2*M) ≤ mean (fun v : Place F => v (θ.traceDual i * s)) :=
    le_mean_of_le fun v => (abs_le.1 (mul v)).1
  have bound := mul_le_mul_of_nonneg_left (abs_le.2 ⟨bot,top⟩) n0.le
  linarith

omit [IsTotallyReal F] in
theorem periodTowerShearPlace_abs_le (hz : IsPrimitiveRoot ζ p)
    (pres : IsPeriodPresentation ζ F θ A) (t : Fin n → ℚ) (h : ∀ i, |t i| ≤ 1)
    (v : Place F) : |v (θ.equivFun.symm t)| ≤ (p : ℝ) := by
  rw [Basis.equivFun_symm_apply, map_sum]
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  refine (Finset.sum_le_sum (fun i _ => ?_)).trans (periodRowBound hz pres v)
  rw [Rat.smul_def,map_mul,map_ratCast,abs_mul]
  refine mul_le_of_le_one_left (abs_nonneg _) ?_
  exact_mod_cast h i

omit [IsTotallyReal F] in
theorem periodTowerFormEntries_integral (q : Query F) {H : Matrix (Fin 2) (Fin 2) F}
    (h : q.lat.IsIntegralForm H) (i j : Fin 2) : IsIntegral ℤ (H i j) := by
  let e (a : Fin 2) : Fin 2 → F := Pi.single a (1 : F)
  have mem (a : Fin 2) : e a ∈ q.lat.carrierModule := (mem_plane q.r_pos q.t).2 fun k => by
    by_cases eq : k = a
    · subst k; simpa only [e,Pi.single_eq_same] using (isIntegral_one : IsIntegral ℤ (1 : F))
    · simpa only [e,Pi.single_eq_of_ne eq] using (isIntegral_zero : IsIntegral ℤ (0 : F))
  have e' := h.val (e i) (mem i) (e j) (mem j)
  simpa only [e, mulVec_single_one, single_dotProduct, one_mul, Matrix.col_apply] using e'

omit [IsTotallyReal F] in
theorem periodTowerFormEntries_bound (q : Query F) {a : ℚ} {H : Matrix (Fin 2) (Fin 2) F}
    (h : q.IsForm a H) (a0 : 0 ≤ a) {M : ℝ} (r1 : 1 ≤ q.r)
    (tBound : ∀ w : Place F, |w q.t| ≤ M) (v : Place F) (i j : Fin 2) :
    |v (H i j)| ≤ (a : ℝ)*q.x*q.r*(1+M^2) := by
  have r1' : (1 : ℝ) ≤ q.r := by exact_mod_cast r1
  have r0 := zero_lt_one.trans_le r1'
  have f1 : (0 : ℝ) ≤ (a : ℝ)*q.x := mul_nonneg (by exact_mod_cast a0)
    (by exact_mod_cast zero_le_one.trans q.one_le_x)
  have large : ((q.r : ℝ)⁻¹) ≤ q.r :=
    (inv_le_one_of_one_le₀ r1').trans r1'
  have e (k : Fin 2) : (q.gram.map v) k k ≤ (q.r : ℝ)*(1+M^2) := by
    fin_cases k
    · change v (q.r : F) ≤ _
      rw [map_ratCast]
      nlinarith [mul_nonneg r0.le (sq_nonneg M)]
    · change v ((q.r : F) * q.t^2 + (q.r : F)⁻¹) ≤ _
      rw [map_add,map_mul,map_pow,map_inv₀,map_ratCast]
      have sq : (v q.t)^2 ≤ M^2 := by
        rw [← sq_abs (v q.t)]
        exact pow_le_pow_left₀ (abs_nonneg _) (tBound v) _
      nlinarith [mul_le_mul_of_nonneg_left sq r0.le]
  have dia (k : Fin 2) : (H.map v) k k ≤ (a : ℝ)*q.x*q.r*(1+M^2) := by
    have hu := Matrix.diag_mono (h.upper v) k
    rw [map_smul_ringHom,Matrix.smul_apply,smul_eq_mul,map_ratCast,Rat.cast_mul] at hu
    exact hu.trans ((mul_le_mul_of_nonneg_left (e k) f1).trans_eq (by ring))
  exact (h.integral.totPos v).posSemidef.abs_apply_le dia i j

end PrimeFiltration.OneField
