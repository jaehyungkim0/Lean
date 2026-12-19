import PrimeFiltration.PeriodMultiplication
import QL.Data.Matrix.Det

namespace PrimeFiltration
open QL Module NumberField Matrix Finset

/-- Apply the multiplication table in one argument to obtain the regular
representation of a written period coefficient vector. -/
def periodRegular {n : ℕ} (T : Fin n → Fin n → Fin n → ℚ) (x : Fin n → ℚ) :
    Matrix (Fin n) (Fin n) ℚ := of fun i j => ∑ k, x k * T i k j

def periodProduct {n : ℕ} (T : Fin n → Fin n → Fin n → ℚ) (x y : Fin n → ℚ) :
    Fin n → ℚ := periodRegular T x *ᵥ y

noncomputable def periodInverse {n : ℕ} (T : Fin n → Fin n → Fin n → ℚ) (x : Fin n → ℚ) :
    Fin n → ℚ := (periodRegular T x)⁻¹ *ᵥ (fun _ => -1)

theorem periodRegular_poly {Γ : Ctx} {n : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ} {x : ∀ i, Fin (n i) → ℚ}
    (hT : Poly Γ T) (hx : Poly Γ x) : Poly Γ fun i => periodRegular (T i) (x i) := by
  have en := hx.enum_of_fun
  apply Poly.lam en
  apply Poly.lam en.weaken
  simp only [periodRegular, Matrix.of_apply]
  apply Poly.finset_sum (Poly.const (1 : ℚ)) (Poly.finset_univ en.weaken.weaken)
  poly

theorem periodProduct_poly {Γ : Ctx} {n : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {x y : ∀ i, Fin (n i) → ℚ} (hT : Poly Γ T) (hx : Poly Γ x) (hy : Poly Γ y) :
    Poly Γ fun i => periodProduct (T i) (x i) (y i) :=
  Poly.mulVec (Poly.const (1 : ℚ)) (periodRegular_poly hT hx) hy

theorem periodInverse_poly {Γ : Ctx} {n : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ} {x : ∀ i, Fin (n i) → ℚ}
    (hT : Poly Γ T) (hx : Poly Γ x) : Poly Γ fun i => periodInverse (T i) (x i) := by
  have M := periodRegular_poly hT hx
  have one : Poly Γ fun i (_ : Fin (n i)) => (-1 : ℚ) :=
    Poly.lam hx.enum_of_fun (Poly.const _)
  exact Poly.mulVec (Poly.const (1 : ℚ)) M.matrix_inv one

variable {p n : ℕ} [hp : Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ F} {A : Fin n → Finset (ZMod p)}

theorem decode_periodOne (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ F θ A) :
    θ.equivFun.symm (fun _ => -1) = 1 := by
  classical
  obtain ⟨⟨H, cosets⟩, partition, _, lifts⟩ := pres
  have avoids (j : Fin n) : 0 ∉ A j := by
    obtain ⟨r, hr⟩ := cosets j
    rintro mem
    obtain ⟨u, eq⟩ := (hr 0).mp mem
    exact (mul_ne_zero r.ne_zero (u : (ZMod p)ˣ).ne_zero) eq.symm
  have dis : (↑(univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint A := by
    intro i _ j _ ne
    exact Finset.disjoint_left.mpr fun a hi hj => ne ((partition a (fun e => avoids i (e ▸ hi))).unique hi hj)
  have union : univ.biUnion A = univ.erase 0 := by
    ext a
    simp only [mem_biUnion, mem_univ, true_and, mem_erase, and_true]
    exact ⟨fun ⟨i, hi⟩ e => avoids i (e ▸ hi), fun nz => (partition a nz).exists⟩
  have val (i : Fin p) : ((ZMod.finEquiv p) i).val = i.val := by
    cases p with
    | zero => exact Fin.elim0 i
    | succ p => rfl
  have all : (∑ a : ZMod p, ζ ^ a.val) = 0 := by
    calc
      _ = ∑ a : Fin p, ζ ^ a.val := by
        symm
        exact Fintype.sum_equiv (ZMod.finEquiv p).toEquiv
          (fun a : Fin p => ζ ^ a.val) (fun a : ZMod p => ζ ^ a.val)
          (fun i => congrArg (ζ ^ ·) (val i).symm)
      _ = _ := by
        rw [Finset.sum_fin_eq_sum_range, ← hz.geom_sum_eq_zero hp.out.one_lt]
        exact Finset.sum_congr rfl fun i hi => dite_eq_left (Finset.mem_range.mp hi)
  have fullSum : (∑ j, (θ j : K)) = -1 := by
    simp_rw [lifts, period]
    rw [← Finset.sum_biUnion dis, union, Finset.sum_erase_eq_sub (mem_univ (0 : ZMod p)), all]
    simp
  have fieldSum : (∑ j, θ j) = -1 := by
    apply Subtype.val_injective
    simpa using fullSum
  simp only [Basis.equivFun_symm_apply, neg_smul, one_smul]
  rw [Finset.sum_neg_distrib, fieldSum, neg_neg]

section MultiplicationTable

variable {d : ℕ} {L : Type} [Field L] [Algebra ℚ L]
    {β : Basis (Fin d) ℚ L} {T : Fin d → Fin d → Fin d → ℚ}

/-- Each column stores the product of the two corresponding basis vectors. -/
def IsMultiplicationTable (β : Basis (Fin d) ℚ L)
    (T : Fin d → Fin d → Fin d → ℚ) : Prop :=
  ∀ i j k, T i j k = β.repr (β j * β k) i

theorem periodRegular_eq_of_table (hT : IsMultiplicationTable β T) (x : Fin d → ℚ) :
    periodRegular T x = Algebra.leftMulMatrix β (β.equivFun.symm x) := by
  ext i j
  rw [Algebra.leftMulMatrix_eq_repr_mul, Basis.equivFun_symm_apply, Finset.sum_mul, map_sum]
  simp only [periodRegular, Matrix.of_apply, smul_mul_assoc, map_smul,
    Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun k _ => congrArg (x k * ·) (hT i k j)

theorem decode_periodProduct_of_table (hT : IsMultiplicationTable β T) (x y : Fin d → ℚ) :
    β.equivFun.symm (periodProduct T x y) = β.equivFun.symm x * β.equivFun.symm y := by
  rw [periodProduct, periodRegular_eq_of_table hT]
  apply β.equivFun.injective
  simp only [LinearEquiv.apply_symm_apply]
  have mul := Algebra.leftMulMatrix_mulVec_repr β (β.equivFun.symm x) (β.equivFun.symm y)
  change (Algebra.leftMulMatrix β (β.equivFun.symm x)) *ᵥ (β.equivFun (β.equivFun.symm y)) = _ at mul
  rwa [LinearEquiv.apply_symm_apply] at mul

end MultiplicationTable

theorem periodRegular_eq (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ F θ A)
    (size : ∀ i, (A i).card = finrank F K) (x : Fin n → ℚ) :
    periodRegular (periodMultiplicationTable p (fun a => (A a).image ZMod.val)) x =
      Algebra.leftMulMatrix θ (θ.equivFun.symm x) :=
  periodRegular_eq_of_table (periodMultiplicationTable_eq hz pres size) x

theorem decode_periodProduct (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ F θ A)
    (size : ∀ i, (A i).card = finrank F K) (x y : Fin n → ℚ) :
    θ.equivFun.symm (periodProduct (periodMultiplicationTable p (fun a => (A a).image ZMod.val)) x y) =
      θ.equivFun.symm x * θ.equivFun.symm y :=
  decode_periodProduct_of_table (periodMultiplicationTable_eq hz pres size) x y

theorem decode_periodInverse (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ F θ A)
    (size : ∀ i, (A i).card = finrank F K) (x : Fin n → ℚ) (nonzero : x ≠ 0) :
    θ.equivFun.symm (periodInverse (periodMultiplicationTable p (fun a => (A a).image ZMod.val)) x) =
      (θ.equivFun.symm x)⁻¹ := by
  have hx : θ.equivFun.symm x ≠ 0 := fun h =>
    nonzero (θ.equivFun.symm.injective (h.trans θ.equivFun.symm.map_zero.symm))
  let a := θ.equivFun.symm x
  have inv : (Algebra.leftMulMatrix θ a)⁻¹ = Algebra.leftMulMatrix θ a⁻¹ := by
    apply Matrix.inv_eq_right_inv
    rw [← map_mul, mul_inv_cancel₀ hx, map_one]
  rw [periodInverse, periodRegular_eq hz pres size, inv]
  have one : (fun _ : Fin n => (-1 : ℚ)) = θ.equivFun 1 := by
    apply θ.equivFun.symm.injective
    rw [decode_periodOne hz pres, LinearEquiv.symm_apply_apply]
  rw [one]
  apply θ.equivFun.injective
  simp only [LinearEquiv.apply_symm_apply]
  have mul := Algebra.leftMulMatrix_mulVec_repr θ a⁻¹ (1 : F)
  change Algebra.leftMulMatrix θ a⁻¹ *ᵥ (θ.equivFun 1) = θ.equivFun (a⁻¹ * 1) at mul
  rwa [mul_one] at mul

end PrimeFiltration
