import PrimeFiltration.SmoothTotientPowerTrace
import PrimeFiltration.PeriodFieldArithmetic

namespace PrimeFiltration

open QL Module Matrix

/-- Solve the trace-pairing system to reduce an arbitrary exponent to the
ambient power basis. All entries of the system are ordinary rational numbers. -/
noncomputable def reducedPower (m n t : ℕ) [NeZero m] : Fin n → ℚ :=
  (of fun (i j : Fin n) => ambientPowerTrace m (i.val+j.val))⁻¹ *ᵥ
    fun i => ambientPowerTrace m (t+i.val)

theorem reducedPower_correct {m n : ℕ} [NeZero m] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {m} ℚ K] {ζ : K} (root : IsPrimitiveRoot ζ m)
    (β : Basis (Fin n) ℚ K) (powers : ∀ i, β i = ζ^i.val) (t : ℕ) :
    reducedPower m n t = β.equivFun (ζ^t) := by
  have gram : (of fun (i j : Fin n) => ambientPowerTrace m (i.val+j.val)) =
      Algebra.traceMatrix ℚ β := by
    ext i j
    simp only [of_apply, ambientPowerTrace_correct root, Algebra.traceMatrix_apply,
      Algebra.traceForm_apply, powers, pow_add]
  have rhs : (fun i : Fin n => ambientPowerTrace m (t+i.val)) =
      Algebra.traceMatrix ℚ β *ᵥ β.equivFun (ζ^t) := by
    rw [Algebra.traceMatrix_of_basis_mulVec]
    funext i
    simp only [ambientPowerTrace_correct root, powers, pow_add]
  rw [reducedPower, gram, rhs, mulVec_mulVec, nonsing_inv_mul _ (Algebra.discr_isUnit_of_basis ℚ β),
    one_mulVec]

theorem reducedPower_poly {Γ : Ctx} {m n t : Γ.ι → ℕ} [∀ i, NeZero (m i)]
    (hm : PolyU Γ m) (hn : PolyU Γ n) (ht : Poly Γ t) :
    Poly Γ fun i => reducedPower (m i) (n i) (t i) := by
  let en := PolyEnum.fin hn
  have gram : Poly Γ fun x => of fun i j : Fin (n x) => ambientPowerTrace (m x) (i.val+j.val) := by
    apply Poly.lam en
    apply Poly.lam en.weaken
    apply ambientPowerTrace_poly hm.weaken.weaken
    exact Poly.var.weaken.fin_val.nat_add Poly.var.fin_val
  have rhs : Poly Γ fun x (i : Fin (n x)) => ambientPowerTrace (m x) (t x+i.val) :=
    Poly.lam en (ambientPowerTrace_poly hm.weaken (ht.weaken.nat_add Poly.var.fin_val))
  exact Poly.mulVec (QL.Poly.const (1 : ℚ)) gram.matrix_inv rhs

/-- Multiplication in the original ambient input coordinates. -/
noncomputable def ambientProductTable (m n : ℕ) [NeZero m] : Fin n → Fin n → Fin n → ℚ :=
  fun k i j => reducedPower m n (i.val+j.val) k

theorem ambientProductTable_correct {m : ℕ} [NeZero m] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {m} ℚ K] {ζ : K} (root : IsPrimitiveRoot ζ m) :
    IsMultiplicationTable (root.powerBasis ℚ).basis (ambientProductTable m (root.powerBasis ℚ).dim) := by
  let b := root.powerBasis ℚ
  have powers (i : Fin b.dim) : b.basis i = ζ^i.val := by rw [b.basis_eq_pow, show b.gen = ζ from root.powerBasis_gen ℚ]
  intro k i j
  rw [ambientProductTable, reducedPower_correct root b.basis powers, pow_add,
    ← powers i, ← powers j]
  rfl

theorem ambientProductTable_poly {Γ : Ctx} {m n : Γ.ι → ℕ} [∀ i, NeZero (m i)]
    (hm : PolyU Γ m) (hn : PolyU Γ n) :
    Poly Γ fun i => ambientProductTable (m i) (n i) := by
  let e := PolyEnum.fin hn
  apply Poly.lam e
  apply Poly.lam e.weaken
  apply Poly.lam e.weaken.weaken
  let Δ := Γ.all fun i => Fin (n i)
  let Ω := Δ.all fun i => Fin (n i.1)
  let ctx3 := Ω.all fun i => Fin (n i.1.1)
  have k : Poly ctx3 (fun z => z.1.1.2.1) := Poly.var.weaken.weaken
  have i : Poly ctx3 (fun z => z.1.2.1.val) := Poly.var.weaken.fin_val
  have j : Poly ctx3 (fun z => z.2.1.val) := Poly.var.fin_val
  exact (reducedPower_poly hm.weaken.weaken.weaken hn.weaken.weaken.weaken (i.nat_add j)).app k

end PrimeFiltration
