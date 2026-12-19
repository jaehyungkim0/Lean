import PrimeFiltration.PeriodShiftedMassCore
import PrimeFiltration.PeriodIdealNorm
import PrimeFiltration.EmbeddingInterpolation

namespace PrimeFiltration.OneField

open QL NumberField Matrix Module Finset
open scoped ENNReal

variable {p n : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {E : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ E} {A : Fin n → Finset (ZMod p)}

theorem periodTracePair_eq (hz : IsPrimitiveRoot ζ p)
    (pres : IsPeriodPresentation ζ E θ A) (size : ∀ i, (A i).card = finrank E K)
    (i j : Fin n) :
    Algebra.trace ℚ E (θ i * θ j) = (if i = j then (p : ℚ) else 0) - finrank E K := by
  obtain ⟨⟨H, cells⟩, partition, neg, lifts⟩ := pres
  have pos : 0 < finrank E K := finrank_pos
  have neq0 (a : Fin n) : 0 ∉ A a := by
    obtain ⟨r, hr⟩ := cells a
    intro mem
    obtain ⟨u, hu⟩ := (hr 0).1 mem
    exact (mul_ne_zero r.ne_zero (u : (ZMod p)ˣ).ne_zero) hu.symm
  by_cases ij : i = j
  · subst j
    simpa using realPeriodTrace hz E (A i) (A i) (θ i) (θ i) (lifts i) (lifts i)
      (neg i) (Or.inl rfl) (size i) (size i)
  · have disjoint : Disjoint (A i) (A j) :=
      Finset.disjoint_left.mpr fun a hi hj => ij ((partition a (fun e => neq0 i (e ▸ hi))).unique hi hj)
    have neq : A i ≠ A j := by
      intro eq
      obtain ⟨a,ha⟩ := Finset.card_pos.1 ((size i).symm ▸ pos)
      exact Finset.disjoint_left.1 disjoint ha (eq ▸ ha)
    simpa only [ij, neq, ite_false] using realPeriodTrace hz E (A i) (A j) (θ i) (θ j)
      (lifts i) (lifts j) (neg j) (Or.inr disjoint) (size i) (size j)

noncomputable def periodIntegerEquiv (hz : IsPrimitiveRoot ζ p)
    (pres : IsPeriodPresentation ζ E θ A) : (Fin n → ℤ) ≃ 𝓞 E where
  toFun z := ⟨θ.equivFun.symm (fun i => (z i : ℚ)),
    (periodCoordinateDenominators_eq_one hz pres _).1 fun _ => Rat.den_intCast _⟩
  invFun z := fun i => (θ.equivFun (z : E) i).num
  left_inv z := by
    change (fun i => (θ.equivFun (θ.equivFun.symm (fun j => (z j : ℚ))) i).num) = z
    rw [LinearEquiv.apply_symm_apply]
    simp
  right_inv z := by
    apply Subtype.ext
    apply θ.equivFun.injective
    rw [LinearEquiv.apply_symm_apply]
    funext i
    have cert := (periodCoordinateDenominators_eq_one hz pres (θ.equivFun (z : E))).2
      ((θ.equivFun.symm_apply_apply (z : E)).symm ▸ z.2)
    exact Rat.coe_int_num_of_den_eq_one (cert i)

variable [IsTotallyReal E]

theorem periodPlaceSumArrow_eq (hz : IsPrimitiveRoot ζ p)
    (pres : IsPeriodPresentation ζ E θ A) (size : ∀ i, (A i).card = finrank E K)
    (x : Fin n → ℝ) :
    mean (fun v : Place E => (∑ i, x i * v (θ i))^2) =
      periodArrowSquare ((p : ℝ)/n) (1/(finrank E K : ℝ)) x := by
  classical
  let h := finrank E K
  have dim : finrank ℚ E = n := by simpa using finrank_eq_card_basis θ
  have nPos : (0 : ℝ) < n := Nat.cast_pos.2 (dim ▸ finrank_pos)
  have hPos : (0 : ℝ) < h := Nat.cast_pos.2 finrank_pos
  have rel : (p : ℝ) = n*h+1 := by
    have tower := finrank_mul_finrank ℚ E K
    rw [dim, IsCyclotomicExtension.Rat.finrank p K, Nat.totient_prime (Fact.out : p.Prime)] at tower
    change n*h = p-1 at tower
    have pp := (Fact.out : p.Prime).pos
    have eq : p = n*h+1 := by omega
    exact_mod_cast eq
  have trace (i j : Fin n) : ∑ v : Place E, v (θ i)*v (θ j) =
      (if i = j then (p : ℝ) else 0) - h := by
    have eq := congrArg ((↑) : ℚ → ℝ) (periodTracePair_eq hz pres size i j)
    rw [QL.trace_eq_sum] at eq
    by_cases eqij : i = j
    · simpa only [map_mul, Rat.cast_sub, eqij, ite_true, Rat.cast_natCast, h] using eq
    · simp only [eqij, ite_false] at eq ⊢
      push_cast at eq
      simpa only [map_mul, h] using eq
  have pair : (∑ v : Place E, (∑ i, x i * v (θ i))^2) =
      ∑ i, ∑ j, (x i*x j)*((if i = j then (p : ℝ) else 0)-h) := by
    simp only [← trace, Finset.mul_sum, pow_two, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun v _ => ?_
    ring
  have collapse : (∑ i, ∑ j, (x i*x j)*((if i = j then (p : ℝ) else 0)-h)) =
      (p : ℝ)*(∑ i, x i^2)-h*(∑ i, x i)^2 := by
    simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    have first : (∑ i, x i*x i*(p : ℝ)) = (p : ℝ)*(∑ i, x i^2) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    have second : (∑ i, ∑ j, x i*x j*(h : ℝ)) = (h : ℝ)*(∑ i, x i)^2 := by
      rw [pow_two, Finset.sum_mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [first, second]
  rw [mean, dim, pair, collapse, periodArrowSquare]
  change ((p : ℝ)*(∑ i, x i^2)-(h : ℝ)*(∑ i, x i)^2)/n =
      ((p : ℝ)/n)*((∑ i, x i^2)-(∑ i, x i)^2/(n+1/(h : ℝ)))
  rw [rel]
  field_simp

set_option maxHeartbeats 1600000 in
/-- The normalized trace Gaussian mass of every translate of the
integers in the presented totally real field is at most `(2s)^n`. -/
theorem periodIntegerShiftedMass_le (hz : IsPrimitiveRoot ζ p)
    (pres : IsPeriodPresentation ζ E θ A) (size : ∀ i, (A i).card = finrank E K)
    {s : ℝ} (hs : 1 ≤ s) (x : Place E → ℝ) :
    (∑' z : 𝓞 E, ENNReal.ofReal (Real.exp (-Real.pi * (mean fun v : Place E =>
      (x v + v (z : E))^2/s^2)))) ≤ ENNReal.ofReal ((2*s)^n) := by
  classical
  let h := finrank E K
  have dim : finrank ℚ E = n := by simpa using finrank_eq_card_basis θ
  have nPos : (0 : ℝ) < n := Nat.cast_pos.2 (dim ▸ finrank_pos)
  have hOne : (1 : ℝ) ≤ h := by exact_mod_cast (Nat.succ_le_iff.2 (finrank_pos (R := E) (M := K)))
  have hPos : (0 : ℝ) < h := zero_lt_one.trans_le hOne
  have rel : (p : ℝ) = n*h+1 := by
    have tower := finrank_mul_finrank ℚ E K
    rw [dim, IsCyclotomicExtension.Rat.finrank p K, Nat.totient_prime (Fact.out : p.Prime)] at tower
    change n*h = p-1 at tower
    have pp := (Fact.out : p.Prime).pos
    have eq : p = n*h+1 := by omega
    exact_mod_cast eq
  have pivot : (1/2 : ℝ) ≤ ((p : ℝ)/n)*(1/(h : ℝ))/(1+1/(h : ℝ)) := by
    rw [rel]
    have eq : (((n : ℝ)*h+1)/n)*(1/(h : ℝ))/(1+1/(h : ℝ)) =
        ((n : ℝ)*h+1)/((n : ℝ)*(h+1)) := by field_simp
    rw [eq, le_div_iff₀ (by positivity)]
    nlinarith only [mul_nonneg nPos.le (sub_nonneg.2 hOne)]
  let w (i : Fin n) := ∑ v : Place E, v (θ.traceDual i) * x v
  have coords (v : Place E) : ∑ i, w i * v (θ i) = x v := by
    calc
      _ = ∑ u : Place E, (∑ i, v (θ i)*u (θ.traceDual i))*x u := by
        simp only [w, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun i _ => by ring
      _ = _ := by simp [realEmbeddingSelector, ite_mul]
  let enc := periodIntegerEquiv hz pres
  rw [← enc.tsum_eq]
  have term (z : Fin n → ℤ) (v : Place E) :
      x v + v ((enc z : 𝓞 E) : E) = ∑ i, (w i + (z i : ℝ)) * v (θ i) := by
    rw [← coords v, show ((enc z : 𝓞 E) : E) = θ.equivFun.symm (fun i => (z i : ℚ)) from rfl]
    simp [Basis.equivFun_symm_apply, Algebra.smul_def, add_mul, Finset.sum_add_distrib]
  have term' (z : Fin n → ℤ) : (mean fun v : Place E => (x v + v ((enc z : 𝓞 E) : E))^2/s^2) =
      periodArrowSquare ((p : ℝ)/n) (1/(h : ℝ)) (fun i => w i + z i)/s^2 := by
    simp_rw [term z]
    rw [show (mean fun v : Place E => (∑ i, (w i + (z i : ℝ)) * v (θ i))^2 / s^2) =
      (mean fun v : Place E => (∑ i, (w i + (z i : ℝ)) * v (θ i))^2) / s^2 from
        by simp only [div_eq_inv_mul, mean_mul_left]]
    rw [periodPlaceSumArrow_eq hz pres size]
  simp_rw [term']
  exact periodArrowShiftedMass (by positivity) (by positivity) hs pivot n w

end PrimeFiltration.OneField
