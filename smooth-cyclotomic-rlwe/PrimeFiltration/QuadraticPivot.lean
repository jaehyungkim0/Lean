import PrimeFiltration.OneField
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Size

/-! An exact alternative to placewise numerical square roots for positive
quadratic pivots. All returned linear polynomials have rational coefficients. -/

namespace PrimeFiltration.OneField

open Module Matrix

/-- Expand each base-four digit into at most three equal integer squares. -/
def natRoots (m : ℕ) : List ℕ :=
  if h : m = 0 then [] else
    List.replicate (m%4) 1 ++ (natRoots (m/4)).map (2*·)
termination_by m
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)

theorem natRoots_squareSum (m : ℕ) : ((natRoots m).map (·^2)).sum = m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rw [natRoots]
    split_ifs with z
    · simp [z]
    · have smaller :=  ih (m/4) (Nat.div_lt_self (Nat.pos_of_ne_zero z) (by decide))
      have scale (l : List ℕ) : (l.map (fun t => (2*t)^2)).sum = 4*(l.map (·^2)).sum := by
        induction l with
        | nil => simp
        | cons a l hl => simp [hl]; ring
      simp only [List.map_append, List.sum_append, List.map_replicate, one_pow, List.sum_replicate,
        nsmul_eq_mul, mul_one, List.map_map, Function.comp_def, scale, smaller, Nat.cast_id]
      exact Nat.mod_add_div m 4

private theorem roots_bounds (m d : ℕ) (small : m < 4^d) :
    (natRoots m).sum + 3 ≤ 3*2^d ∧ (natRoots m).length ≤ 3*d := by
  induction d generalizing m with
  | zero =>
    have : m = 0 := by simpa using small
    simp [this, natRoots]
  | succ d ih =>
    by_cases z : m = 0
    · have := Nat.two_pow_pos d
      simp [z, natRoots]; omega
    have lt : m/4 < 4^d := (Nat.div_lt_iff_lt_mul (by decide)).mpr (by simpa [Nat.pow_succ] using small)
    obtain ⟨total, length⟩ := ih _ lt
    have rem := Nat.mod_lt m (by decide : 0 < 4)
    rw [natRoots]; simp only [z, ↓reduceDIte]
    have scale (l : List ℕ) : (l.map (2*·)).sum = 2*l.sum := by
      induction l with
      | nil => simp
      | cons a l h => simp [h]; ring
    simp only [List.sum_append, List.sum_replicate, nsmul_eq_mul, mul_one, scale,
      List.length_append, List.length_replicate, List.length_map, Nat.pow_succ, Nat.cast_id]
    omega

/-- The total absolute amplitude of the digits is bounded independently of
the binary precision, even if all signs agree. -/
theorem natRoots_amplitude (m : ℕ) : (natRoots m).sum^2 ≤ 36*m := by
  by_cases z : m = 0
  · simp [z, natRoots]
  obtain ⟨h, _⟩ := roots_bounds m (Nat.log 4 m + 1) (Nat.lt_pow_succ_log_self (by decide) m)
  have low := Nat.pow_log_le_self 4 z
  have b : (natRoots m).sum ≤ 6 * 2^(Nat.log 4 m) := by rw [Nat.pow_succ] at h; omega
  calc
    _ ≤ (6*2^(Nat.log 4 m))^2 := Nat.pow_le_pow_left b _
    _ = 36*4^(Nat.log 4 m) := by rw [mul_pow, ← pow_mul, Nat.mul_comm _ 2, pow_mul]; norm_num
    _ ≤ _ := Nat.mul_le_mul_left _ low

theorem natRoots_length (m : ℕ) : (natRoots m).length ≤ 3*(Nat.log 4 m + 1) :=
  (roots_bounds m _ (Nat.lt_pow_succ_log_self (by decide) m)).2

/-- Rational squares for a nonnegative rational, using only its supplied
numerator and denominator. -/
def ratRoots (q : ℚ) : List ℚ :=
  (natRoots (q.num.natAbs*q.den)).map fun (t : ℕ) => (t : ℚ)/q.den

private theorem ratMass (q : ℚ) (l : List ℕ) :
    ((l.map fun (t : ℕ) => (t : ℚ)/q.den).map (·^2)).sum = ((l.map (·^2)).sum : ℕ)/ (q.den : ℚ)^2 := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_pow, div_pow, add_div, ih]

theorem ratRoots_squareSum {q : ℚ} (hq : 0 ≤ q) : ((ratRoots q).map (·^2)).sum = q := by
  rw [ratRoots, ratMass, natRoots_squareSum, Nat.cast_mul]
  have hn : 0 ≤ q.num := Rat.num_nonneg.mpr hq
  have den : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_nz
  rw [show (q.num.natAbs : ℚ) = (q.num : ℚ) by rw [← Int.cast_natCast, Int.natAbs_of_nonneg hn],
    ← Rat.mul_den_eq_num]
  field_simp

theorem ratRoots_amplitude {q : ℚ} (hq : 0 ≤ q) : (ratRoots q).sum^2 ≤ 36*q := by
  let m := q.num.natAbs*q.den
  have S (l : List ℕ) : (l.map fun (t : ℕ) => (t : ℚ)/q.den).sum = (l.sum : ℚ)/q.den := by
    induction l with
    | nil => simp
    | cons a l h => simp only [List.map_cons, List.sum_cons, Nat.cast_add, add_div, h]
  have h := natRoots_amplitude m
  have hp : (0 : ℚ) < q.den := by exact_mod_cast q.den_pos
  have eq : (q.num.natAbs : ℚ) = (q.num : ℚ) := by rw [← Int.cast_natCast, Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hq)]
  rw [ratRoots, S, div_pow, div_le_iff₀ (sq_pos_of_pos hp)]
  change ((natRoots m).sum : ℚ)^2 ≤ _
  calc
    _ ≤ 36*(m:ℚ) := by exact_mod_cast h
    _ = _ := by simp [m, eq, ← Rat.mul_den_eq_num]; ring

/-- Binary lengths bound the number of square factors that consume random
signs. This also covers q = 0. -/
theorem ratRoots_length (q : ℚ) :
    (ratRoots q).length ≤ 3*(q.num.natAbs.size + q.den.size + 1) := by
  let m := q.num.natAbs*q.den
  have l : Nat.log 4 m ≤ m.size := by
    by_cases z : m = 0
    · simp [z]
    have p : 2^(Nat.log 4 m) ≤ m := (Nat.pow_le_pow_left (by decide : 2 ≤ 4) _).trans
      (Nat.pow_log_le_self 4 z)
    exact (Nat.lt_size.mpr p).le
  have s : m.size ≤ q.num.natAbs.size + q.den.size := by
    apply Nat.size_le.mpr
    rw [Nat.pow_add]
    exact Nat.mul_lt_mul_of_lt_of_le (Nat.lt_size_self _) (Nat.lt_size_self _).le (by positivity)
  change (List.map _ (natRoots m)).length ≤ _
  rw [List.length_map]
  exact (natRoots_length m).trans (by omega)

/-- The pair (a,b) represents the field element a*h+b. -/
def pivotRoots (T N : ℚ) : List (ℚ × ℚ) :=
  ((ratRoots (1/T)).map fun a => (a,0)) ++ ((ratRoots (N/T)).map fun b => (0,b))

theorem pivotRoots_length (T N : ℚ) :
    (pivotRoots T N).length ≤ 3*((1/T).num.natAbs.size + (1/T).den.size +
      (N/T).num.natAbs.size + (N/T).den.size + 2) := by
  simp only [pivotRoots, List.length_append, List.length_map]
  have a := ratRoots_length (1/T)
  have b := ratRoots_length (N/T)
  omega

/-- The polynomial identity holds over every quadratic extension represented
in a two-element basis, including one step between higher-degree fields. -/
theorem quadraticIdentity {L E : Type*} [Field L] [Field E] [Algebra L E]
    (b : Basis (Fin 2) L E) (x : E) :
    let M := Algebra.leftMulMatrix b x
    x^2 + algebraMap L E M.det = algebraMap L E M.trace * x := by
  let M := Algebra.leftMulMatrix b x
  have col (j : Fin 2) : x*b j = algebraMap L E (M 0 j)*b 0 + algebraMap L E (M 1 j)*b 1 := by
    simpa only [M, Algebra.leftMulMatrix_eq_repr_mul, Fin.sum_univ_two, Algebra.smul_def]
      using (b.sum_repr (x*b j)).symm
  dsimp only
  apply mul_right_cancel₀ (b.ne_zero 0)
  change (x^2 + algebraMap L E M.det)*b 0 = algebraMap L E M.trace*x*b 0
  rw [Matrix.det_fin_two, Matrix.trace_fin_two, map_sub, map_mul, map_mul, map_add]
  linear_combination (x - algebraMap L E (M 1 1)) * col 0 + algebraMap L E (M 1 0) * col 1

/-- On an absolutely quadratic totally real field, a totally positive pivot
always passes both rational sign tests. -/
theorem quadraticPivot_positive {E : Type} [Field E] [NumberField E] (b : Basis (Fin 2) ℚ E)
    (x : E) (realField : ∀ w : E →+* ℂ, ∃ v : E →+* ℝ, w = Complex.ofRealHom.comp v)
    (positive : ∀ v : E →+* ℝ, 0 < v x) :
    0 < (Algebra.leftMulMatrix b x).trace ∧ 0 < (Algebra.leftMulMatrix b x).det := by
  classical
  let e : Fin 2 ≃ (E →ₐ[ℚ] ℂ) := (Fintype.equivFinOfCardEq (by
    rw [AlgHom.card, Module.finrank_eq_card_basis b, Fintype.card_fin])).symm
  obtain ⟨v₀, h₀⟩ := realField (e 0).toRingHom
  obtain ⟨v₁, h₁⟩ := realField (e 1).toRingHom
  have v0 : e 0 x = (v₀ x:ℂ) := congrArg (fun f : E →+* ℂ => f x) h₀
  have v1 : e 1 x = (v₁ x:ℂ) := congrArg (fun f : E →+* ℂ => f x) h₁
  have tr := trace_eq_sum_embeddings (K := ℚ) (x := x) ℂ
  have nr := Algebra.norm_eq_prod_embeddings ℚ ℂ x
  rw [← e.sum_comp, Fin.sum_univ_two, v0, v1] at tr
  rw [← e.prod_comp, Fin.prod_univ_two, v0, v1] at nr
  rw [← Algebra.trace_eq_matrix_trace, ← Algebra.norm_eq_matrix_det]
  have rt : (Algebra.trace ℚ E x : ℝ) = v₀ x+v₁ x := by
    apply Complex.ofReal_injective
    push_cast
    exact tr
  have rn : (Algebra.norm ℚ x : ℝ) = v₀ x*v₁ x := by
    apply Complex.ofReal_injective
    push_cast
    exact nr
  constructor
  · exact_mod_cast (rt.symm ▸ add_pos (positive v₀) (positive v₁) : 0 < (Algebra.trace ℚ E x:ℝ))
  · exact_mod_cast (rn.symm ▸ mul_pos (positive v₀) (positive v₁) : 0 < (Algebra.norm ℚ x:ℝ))

theorem pivotRoots_correct {E : Type} [Field E] [NumberField E] (b : Basis (Fin 2) ℚ E)
    (x : E) (M : Matrix (Fin 2) (Fin 2) ℚ) (rep : M = Algebra.leftMulMatrix b x)
    (hT : 0 < M.trace) (hN : 0 < M.det) :
    ((pivotRoots M.trace M.det).map fun ab => ((ab.1 : E)*x + (ab.2 : E))^2).sum = x := by
  have l (s : List ℚ) : (s.map fun (a : ℚ) => ((a:E)*x)^2).sum = ((s.map (·^2)).sum : ℚ)*x^2 := by
    induction s with
    | nil => simp
    | cons a s h =>
      simp only [List.map_cons, List.sum_cons, h, Rat.cast_add, Rat.cast_pow]
      ring
  have r (s : List ℚ) : (s.map fun (a : ℚ) => (a:E)^2).sum = ((s.map (·^2)).sum : ℚ) := by
    induction s with
    | nil => simp
    | cons a s h => simp only [List.map_cons, List.sum_cons, Rat.cast_add, Rat.cast_pow, h]
  simp only [pivotRoots, List.map_append, List.sum_append, List.map_map, Function.comp_def,
    Rat.cast_zero, zero_mul, zero_add, add_zero, l, r, ratRoots_squareSum (by positivity : 0 ≤ 1/M.trace),
    ratRoots_squareSum (div_nonneg hN.le hT.le), Rat.cast_div, Rat.cast_one]
  have tr : (M.trace : E) ≠ 0 := by exact_mod_cast hT.ne'
  have e := quadraticIdentity b x
  change x^2 + ((Algebra.leftMulMatrix b x).det : E) = ((Algebra.leftMulMatrix b x).trace : E)*x at e
  rw [← rep] at e
  field_simp
  linear_combination e

end PrimeFiltration.OneField
