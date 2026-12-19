import PrimeFiltration.PeriodIntegers

/-! Initialization of Construction 17.15 on the paper's encoded inputs.
A common positive denominator suffices for the initial integral metric. -/

namespace PrimeFiltration.OneField

open QL QL.P01 Module Matrix
open scoped BigOperators

variable {n δ : ℕ}

/-- The input carries a denominator for each fractional ideal. -/
def idealFactors (x : WrittenLattice n δ) : List ℕ :=
  List.ofFn fun i => (x.1 i).1

/-- Positive denominators of every rational coefficient of the written metric. -/
def gramFactors (x : WrittenLattice n δ) : List ℕ :=
  (List.ofFn fun i => (List.ofFn fun j => List.ofFn fun k => (x.2 i j k).den).flatten).flatten

/-- An exact, possibly nonminimal, initialization scale. -/
def initialScale (x : WrittenLattice n δ) : ℕ :=
  (idealFactors x).prod * (idealFactors x).prod * (gramFactors x).prod

/-- The output can retain the written metric and a positive scalar, or
materialize the matrix by this entrywise operation. -/
def initialGram (x : WrittenLattice n δ) : Matrix (Fin δ) (Fin δ) (Fin n → ℚ) :=
  fun i j k => initialScale x * x.2 i j k

private theorem dvd_gram (x : WrittenLattice n δ) (i j : Fin δ) (k : Fin n) :
    (x.2 i j k).den ∣ (gramFactors x).prod := by
  apply List.dvd_prod
  simp [gramFactors]

private theorem prod_pos {l : List ℕ} (h : ∀ t ∈ l, 0 < t) : 0 < l.prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    exact Nat.mul_pos (h a (by simp)) (ih (fun t ht => h t (by simp [ht])))

private theorem integral_multiple {F : Type} [Field F] [NumberField F] {a b : ℕ} (d : a ∣ b)
    {z : F} (hz : IsIntegral ℤ ((a : F)*z)) : IsIntegral ℤ ((b : F)*z) := by
  obtain ⟨c, rfl⟩ := d
  rw [Nat.cast_mul, mul_right_comm, mul_comm _ (c : F)]
  exact (isIntegral_natCast _).mul hz

variable {F : Type} [Field F] [NumberField F] (θ : Basis (Fin n) ℚ F)
  (x : WrittenLattice n δ) (U : HermitianLattice F (Fin δ))

theorem initialScale_pos (enc : IsEncodingOf θ x U) : 0 < initialScale x := by
  have hD : 0 < (idealFactors x).prod := by
    apply prod_pos
    simp only [idealFactors, List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff]
    exact fun i => (enc.1 i).2.1.1
  have hG : 0 < (gramFactors x).prod := by
    apply prod_pos
    simp [gramFactors]
    rintro _ i j k rfl
    exact (x.2 i j k).den_pos
  exact Nat.mul_pos (Nat.mul_pos hD hD) hG

private theorem integral_coord (enc : IsEncodingOf θ x U) (i : Fin δ)
    (y : Fin δ → F) (hy : y ∈ U.carrierModule) :
    IsIntegral ℤ (((idealFactors x).prod : F) * y i) := by
  have hi := (enc.2.1 y).mp hy i
  have localInt : IsIntegral ℤ (((x.1 i).1 : F) * y i) := by
    generalize hval : y i = v at hi ⊢
    clear hval
    induction hi using Submodule.span_induction with
    | mem t ht =>
      obtain ⟨j, rfl⟩ := ht
      exact (enc.1 i).2.1.2 j
    | zero => simpa only [mul_zero] using (isIntegral_zero : IsIntegral ℤ (0 : F))
    | add a b _ _ ha hb => simpa only [mul_add] using ha.add hb
    | smul a b _ hb =>
      rw [Algebra.smul_def, mul_left_comm]
      exact (isIntegral_algebraMap).mul hb
  apply integral_multiple _ localInt
  apply List.dvd_prod
  simp [idealFactors]

private theorem integral_gram (hθ : ∀ k, IsIntegral ℤ (θ k)) (i j : Fin δ) :
    IsIntegral ℤ (((gramFactors x).prod : F) * θ.equivFun.symm (x.2 i j)) := by
  rw [Basis.equivFun_symm_apply, Finset.mul_sum]
  apply IsIntegral.sum
  intro k _
  have hd := dvd_gram x i j k
  have scalar : IsIntegral ℤ (((gramFactors x).prod : ℚ) * x.2 i j k) := by
    apply integral_multiple hd
    rw [mul_comm, Rat.mul_den_eq_num]
    exact isIntegral_intCast _
  rw [Algebra.smul_def, ← mul_assoc, ← map_natCast (algebraMap ℚ F), ← map_mul]
  exact (scalar.algebraMap (B := F)).mul (hθ k)

theorem initialGram_decode :
    (initialGram x).map θ.equivFun.symm =
      (initialScale x : F) • x.2.map θ.equivFun.symm := by
  ext i j
  change θ.equivFun.symm ((initialScale x : ℚ) • x.2 i j) =
    (initialScale x : F) * θ.equivFun.symm (x.2 i j)
  rw [map_smul, Algebra.smul_def, map_natCast]

/-- At every place the computed matrix evaluates to exactly the advertised
multiple of the metric, on arbitrary projective encoded inputs. -/
theorem initialGram_atPlace (enc : IsEncodingOf θ x U) (v : Place F) :
    ((initialGram x).map θ.equivFun.symm).map v = (initialScale x : ℝ) • U.metric.gram v := by
  rw [initialGram_decode, enc.2.2 v]
  ext i j
  simp [Matrix.map_apply]

/-- The actual initialized form is integral, symmetric, and positive on
the module in the paper's sense. -/
theorem initialGram_integral (enc : IsEncodingOf θ x U) (v₀ : Place F)
    (hθ : ∀ k, IsIntegral ℤ (θ k)) :
    U.IsIntegralForm ((initialGram x).map θ.equivFun.symm) := by
  have atv := initialGram_atPlace θ x U enc
  have pos : (0 : ℝ) < initialScale x := by exact_mod_cast initialScale_pos θ x U enc
  constructor
  · ext i j
    apply v₀.injective
    have H := congrFun (congrFun (U.metric.posDef v₀).isHermitian.eq i) j
    have H' : U.metric.gram v₀ j i = U.metric.gram v₀ i j := by simpa using H
    exact (congrFun (congrFun (atv v₀) j) i).trans
      ((congrArg ((initialScale x : ℝ) * ·) H').trans (congrFun (congrFun (atv v₀) i) j).symm)
  · intro y hy z hz
    rw [initialGram_decode]
    unfold dotProduct Matrix.mulVec
    simp only [dotProduct, Finset.mul_sum]
    apply IsIntegral.sum
    intro i _
    apply IsIntegral.sum
    intro j _
    have h := ((integral_coord θ x U enc i y hy).mul (integral_gram θ x hθ i j)).mul
      (integral_coord θ x U enc j z hz)
    convert h using 1
    simp [initialScale, Matrix.map_apply]
    ring
  · intro v y _ hy
    rw [atv, Matrix.smul_mulVec, dotProduct_smul]
    have hp := (U.metric.posDef v).dotProduct_mulVec_pos hy
    exact mul_pos pos (by simpa using hp)

/-- A positive scalar making the rational Gram entry 1+1/m integral has to
be a multiple of m, even while that entry lies between one and two. -/
theorem exactScale_divisibility (m b : ℕ) (hm : 0 < m) (z : ℤ)
    (integralEntry : (b:ℚ)*(1+1/(m:ℚ)) = z) : m ∣ b := by
  have nz : (m:ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  have e : (b:ℚ)*m+b = (z:ℚ)*m := by
    field_simp at integralEntry
    linarith
  have eq : (b:ℤ)*m+b = z*m := by exact_mod_cast e
  have dvd : (m:ℤ) ∣ (b:ℤ) := ⟨z-b, by nlinarith⟩
  exact_mod_cast dvd

end PrimeFiltration.OneField
