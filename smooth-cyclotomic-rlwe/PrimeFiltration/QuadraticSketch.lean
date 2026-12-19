import PrimeFiltration.PeriodSketch
import PrimeFiltration.QuadraticCoordinates

/-! Construct the covariance input of the signed projection from a positive
quadratic pivot and its encoded linear functional. -/

namespace PrimeFiltration.OneField

open QL QL.Descent Module Matrix Finset
open scoped MatrixOrder

/-- Rational coordinates of ((a h + b) u), where M is multiplication by h. -/
def pivotRow {r : ℕ} (M : Matrix (Fin 2) (Fin 2) ℚ) (u : Fin r → Fin 2 → ℚ)
    (ab : ℚ × ℚ) : Fin r → Fin 2 → ℚ :=
  fun j => ab.1 • (M *ᵥ u j) + ab.2 • u j

/-- All square factors of the encoded quadratic pivot h u². -/
def pivotRows {r : ℕ} (M : Matrix (Fin 2) (Fin 2) ℚ) (u : Fin r → Fin 2 → ℚ) :
    List (Fin r → Fin 2 → ℚ) :=
  (pivotRoots M.trace M.det).map (pivotRow M u)

theorem readMul {E : Type} [Field E] [NumberField E] (θ : Basis (Fin 2) ℚ E)
    (h : E) (x : Fin 2 → ℚ) :
    θ.equivFun.symm (Algebra.leftMulMatrix θ h *ᵥ x) = h * θ.equivFun.symm x := by
  apply θ.equivFun.injective
  rw [LinearEquiv.apply_symm_apply]
  have eq := Algebra.leftMulMatrix_mulVec_repr θ h (θ.equivFun.symm x)
  change Algebra.leftMulMatrix θ h *ᵥ (θ.equivFun (θ.equivFun.symm x)) =
    θ.equivFun (h * θ.equivFun.symm x) at eq
  rw [LinearEquiv.apply_symm_apply] at eq
  exact eq

private theorem readPivot {E : Type} [Field E] [NumberField E] {r : ℕ}
    (θ : Basis (Fin 2) ℚ E) (h : E) (v : Place E) (u : Fin r → Fin 2 → ℚ) (ab : ℚ × ℚ) (j : Fin r) :
    readFun θ v (pivotRow (Algebra.leftMulMatrix θ h) u ab) j =
      v ((ab.1:E)*h + (ab.2:E)) * readFun θ v u j := by
  change v (θ.equivFun.symm (ab.1 • ((Algebra.leftMulMatrix θ h) *ᵥ u j) + ab.2 • u j)) = _
  rw [map_add, θ.equivFun.symm.map_smul, θ.equivFun.symm.map_smul, readMul]
  have cast (q : ℚ) : algebraMap ℚ E q = (q:E) := rfl
  simp only [Algebra.smul_def, map_add, map_mul, readFun, cast, map_ratCast]
  ring

private theorem mapSquares {E : Type} [Field E] [NumberField E] (v : Place E) (h : E)
    (l : List (ℚ × ℚ)) :
    (l.map fun ab => (v ((ab.1:E)*h + (ab.2:E)))^2).sum =
    v ((l.map fun ab => ((ab.1:E)*h + (ab.2:E))^2).sum) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih, v.map_add (_^2) _, v.map_pow]

private theorem sumScaled {α : Type} (l : List α) (f : α → ℝ) (z w : ℝ) :
    (l.map fun a => (f a*z)*(f a*w)).sum = (l.map fun a => f a ^ 2).sum * (z*w) := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

/-- Exact, simultaneously at all real places, with no numerical accuracy
assumption about a square root or a field embedding. -/
theorem pivotRows_covariance {E : Type} [Field E] [NumberField E] {r : ℕ}
    (θ : Basis (Fin 2) ℚ E) (h : E) (M : Matrix (Fin 2) (Fin 2) ℚ)
    (rep : M = Algebra.leftMulMatrix θ h) (hT : 0 < M.trace) (hN : 0 < M.det)
    (v : Place E) (u : Fin r → Fin 2 → ℚ) :
    ∑ l : Fin (pivotRows M u).length, sqf (readFun θ v ((pivotRows M u).get l)) =
      v h • sqf (readFun θ v u) := by
  ext j k
  simp only [Matrix.sum_apply, sqf, vecMulVec_apply, Matrix.smul_apply, smul_eq_mul]
  rw [← List.sum_ofFn]
  change (List.ofFn (fun i : Fin (pivotRows M u).length =>
    (fun f => readFun θ v f j * readFun θ v f k) ((pivotRows M u)[(i:ℕ)]))).sum = _
  rw [List.ofFn_getElem_eq_map (pivotRows M u) (fun f => readFun θ v f j * readFun θ v f k)]
  simp only [pivotRows, List.map_map, Function.comp_def]
  subst M
  simp_rw [readPivot]
  rw [sumScaled, mapSquares, pivotRoots_correct θ h _ rfl hT hN]

/-- Join all pivots of a rank-r diagonal factorization. The rows are ordinary
rational period-coordinate arrays, including when the input denominators are large. -/
def factorRows {r : ℕ} (pivots : List (Matrix (Fin 2) (Fin 2) ℚ × (Fin r → Fin 2 → ℚ))) :
    List (Fin r → Fin 2 → ℚ) := pivots.flatMap (fun t => pivotRows t.1 t.2)

/-- Executable entry point on diagonalized quadratic period data. Each pivot
is supplied by its two rational period coefficients. -/
def periodFactors {r : ℕ} (p : ℕ) (data : List ((Fin 2 → ℚ) × (Fin r → Fin 2 → ℚ))) :
    List (Fin r → Fin 2 → ℚ) :=
  factorRows (data.map fun t => (periodMulMatrix p t.1, t.2))

private noncomputable def covariance {r : ℕ} {E : Type} [Field E] [NumberField E]
    (θ : Basis (Fin 2) ℚ E) (v : Place E) (rows : List (Fin r → Fin 2 → ℚ)) :
    Matrix (Fin r) (Fin r) ℝ := (rows.map fun f => sqf (readFun θ v f)).sum

private theorem covariance_eq {r : ℕ} {E : Type} [Field E] [NumberField E]
    (θ : Basis (Fin 2) ℚ E) (v : Place E) (rows : List (Fin r → Fin 2 → ℚ)) :
    (∑ l : Fin rows.length, sqf (readFun θ v (rows.get l))) = covariance θ v rows := by
  rw [← List.sum_ofFn]
  exact congrArg List.sum (List.ofFn_getElem_eq_map rows (fun f => sqf (readFun θ v f)))

/-- The field-valued Gram matrix supplied by the diagonalization, read at v. -/
noncomputable def pivotSum {r : ℕ} {E : Type} [Field E] [NumberField E]
    (θ : Basis (Fin 2) ℚ E) (v : Place E) (data : List ((Fin 2 → ℚ) × (Fin r → Fin 2 → ℚ))) :
    Matrix (Fin r) (Fin r) ℝ :=
  (data.map fun t => v (θ.equivFun.symm t.1) • sqf (readFun θ v t.2)).sum

/-- Covariance for all the pivots of a written diagonalization simultaneously. -/
theorem periodFactors_covariance {p r : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin 2) ℚ F} {A : Fin 2 → Finset (ZMod p)}
    (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ F θ A) (v : Place F)
    (data : List ((Fin 2 → ℚ) × (Fin r → Fin 2 → ℚ)))
    (pos : ∀ t ∈ data, 0 < (periodMulMatrix p t.1).trace ∧ 0 < (periodMulMatrix p t.1).det) :
    (∑ l : Fin (periodFactors p data).length, sqf (readFun θ v ((periodFactors p data).get l))) =
      pivotSum θ v data := by
  rw [covariance_eq]
  induction data with
  | nil => simp [periodFactors, factorRows, covariance, pivotSum]
  | cons t ts ih =>
    have one := pivotRows_covariance θ (θ.equivFun.symm t.1) _ (periodMulMatrix_correct hz pres t.1)
      (pos t (by simp)).1 (pos t (by simp)).2 v t.2
    rw [covariance_eq] at one
    have tail := ih fun a ha => pos a (by simp [ha])
    change covariance θ v (pivotRows (periodMulMatrix p t.1) t.2 ++ periodFactors p ts) =
      v (θ.equivFun.symm t.1) • sqf (readFun θ v t.2) + pivotSum θ v ts
    simpa only [covariance, List.map_append, List.sum_append] using congrArg₂ (· + ·) one tail

/-- The signed projection uses s independent bit rows and only rational
coordinate arithmetic on the input. -/
def periodTrial {r : ℕ} (p s : ℕ) (data : List ((Fin 2 → ℚ) × (Fin r → Fin 2 → ℚ)))
    (bits : Fin s → Fin (periodFactors p data).length → Bool) :
    Fin s → Fin r → Fin 2 → ℚ := signedRows (periodFactors p data).get bits

/-- Number of coordinate bits used for signs, bounded linearly in the binary
lengths of the two rational weights for every pivot, per independent row. -/
theorem periodTrial_signBits {r : ℕ} (p s : ℕ) (data : List ((Fin 2 → ℚ) × (Fin r → Fin 2 → ℚ))) :
    s*(periodFactors p data).length ≤ s*(data.map fun t =>
      let M := periodMulMatrix p t.1
      3*((1/M.trace).num.natAbs.size + (1/M.trace).den.size +
        (M.det/M.trace).num.natAbs.size + (M.det/M.trace).den.size + 2)).sum := by
  apply Nat.mul_le_mul_left
  induction data with
  | nil => simp [periodFactors, factorRows]
  | cons t ts ih =>
    change (pivotRows (periodMulMatrix p t.1) t.2 ++ periodFactors p ts).length ≤ _ + _
    rw [List.length_append]
    apply Nat.add_le_add _ ih
    simpa only [pivotRows, List.length_map] using pivotRoots_length (periodMulMatrix p t.1).trace
      (periodMulMatrix p t.1).det

/-- Failure bound of the concrete trial starting with written quadratic
pivot coefficients. The upper PSD bound and unit-vector hypotheses are the
geometric input conditions, and no square decomposition is an input. -/
theorem periodTrial_failure {p r s m : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin 2) ℚ F} {A : Fin 2 → Finset (ZMod p)} {V : Type} [Fintype V]
    (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ F θ A)
    (places : V → Place F) (data : List ((Fin 2 → ℚ) × (Fin r → Fin 2 → ℚ)))
    (pos : ∀ t ∈ data, 0 < (periodMulMatrix p t.1).trace ∧ 0 < (periodMulMatrix p t.1).det)
    (T : V → Matrix (Fin r) (Fin r) ℝ) {b ε : ℝ} (hb : 0 < b)
    (upper : ∀ v, pivotSum θ (places v) data ≤ b • T v) (hε : 0 < ε) (hε4 : ε ≤ 4) (hs : 0 < s)
    (Z : V → Finset (Fin r → ℂ)) (pairs : V → Finset ((Fin r → ℂ) × (Fin r → ℂ)))
    (num : ∀ v, (Z v).card ≤ m) (num₂ : ∀ v, (pairs v).card ≤ m)
    (unit : ∀ v, ∀ z ∈ Z v, hermitianProduct (T v) z = 1)
    (unit₂ : ∀ v, ∀ z ∈ pairs v, hermitianProduct (T v) z.1 = 1 ∧ hermitianProduct (T v) z.2 = 1)
    (enough : 32*Real.log (16*(Fintype.card V + 1 : ℝ)*(m+1)) ≤ ε^2*s) :
    let cap := 4*b*Real.log (8*(Fintype.card V + 1 : ℝ)*(m+1)*(s+1))
    (PMF.uniformOfFintype (Fin s → Fin (periodFactors p data).length → Bool)).prob {bits |
      ¬ SketchEvent (fun v => pivotSum θ (places v) data) Z pairs cap (Real.sqrt 2*ε*b)
        (fun v i => readFun θ (places v) (periodTrial p s data bits i))} ≤ 1/2 :=
  signedRows_failure θ places _ T _ hb (fun v => periodFactors_covariance hz pres (places v) data pos)
    upper hε hε4 hs Z pairs num num₂ unit unit₂ enough

end PrimeFiltration.OneField
