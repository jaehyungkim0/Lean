import PrimeFiltration.PeriodIdealInverseGroup
import QL.Data.ZModule.Hermite
import QL.P01.Data.Input.Basic

namespace PrimeFiltration.OneField

open QL QL.P01 Matrix Module NumberField

/-- Write a rational generating matrix using the least denominator and
the HNF of the resulting integral row group. -/
noncomputable def periodCanonicalIdeal {n : ℕ} (R : Matrix (Fin n) (Fin n) ℚ) :
    ℕ × Matrix (Fin n) (Fin n) ℤ :=
  (R.den, hnfBasis n (rowSpan R.num))

theorem periodCanonicalIdeal_poly {Γ : Ctx} {n : Γ.ι → ℕ}
    {R : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℚ} (hn : PolyU Γ n) (hR : Poly Γ R) :
    Poly Γ fun i => periodCanonicalIdeal (R i) :=
  hR.matrix_den.mk (Poly.hnfBasis (PolyEnum.fin hn) (Poly.rowSpan (PolyEnum.fin hn) hR.matrix_num))

noncomputable def periodReadIdealRow {n : ℕ} {F : Type} [Field F] [NumberField F]
    (θ : Basis (Fin n) ℚ F) (d : ℕ) : (Fin n → ℤ) →ₗ[ℤ] F where
  toFun y := θ.equivFun.symm fun j => (y j : ℚ) / d
  map_add' x y := by
    rw [← map_add]
    congr 1
    funext j
    simp [add_div]
  map_smul' k x := by
    rw [← map_zsmul]
    congr 1
    funext j
    simp [zsmul_eq_mul, mul_div_assoc]

variable {p n : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ F} {A : Fin n → Finset (ZMod p)}

set_option maxHeartbeats 1600000 in
private theorem periodCanonicalIdeal_rows (R : Matrix (Fin n) (Fin n) ℚ)
    {I : FractionalIdealOf F} (nz : I ≠ 0)
    (span : Submodule.span ℤ (Set.range fun j => θ.equivFun.symm (R j)) = NumberFields.grp I) :
    let H := (periodCanonicalIdeal R).2
    IsHNF H ∧
      Submodule.span ℤ (Set.range fun j => periodReadIdealRow θ R.den (H j)) = NumberFields.grp I := by
  intro H
  let read := periodReadIdealRow θ R.den
  have inj : Function.Injective read := by
    intro x y eq
    have e := θ.equivFun.symm.injective eq
    have d : (R.den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 R.den_ne_zero
    funext j
    have eq' : (x j : ℚ) / R.den = (y j : ℚ) / R.den := congrFun e j
    rw [div_eq_mul_inv, div_eq_mul_inv] at eq'
    exact_mod_cast mul_right_cancel₀ (inv_ne_zero d) eq' 
  have rows : (rowSpan R.num).map read = NumberFields.grp I := by
    rw [rowSpan, Submodule.map_span, ← Set.range_comp, ← span]
    apply congrArg (Submodule.span ℤ)
    apply congrArg Set.range
    funext j
    exact congrArg θ.equivFun.symm (funext (R.num_div_den j))
  have rank : finrank ℤ (rowSpan R.num) = n := calc
    finrank ℤ (rowSpan R.num) = finrank ℤ ((rowSpan R.num).map read) :=
      (Submodule.equivMapOfInjective read inj _).finrank_eq
    _ = finrank ℤ (NumberFields.grp I) := by rw [rows]
    _ = n := (zrk_ideal nz).trans (by simpa using finrank_eq_card_basis θ)
  obtain ⟨normal, explained⟩ := hnfBasis_spec rank
  refine ⟨normal,?_⟩
  have eq := congrArg (Submodule.map read) explained
  change (rowSpan H).map read = (rowSpan R.num).map read at eq
  rw [rowSpan, Submodule.map_span, ← Set.range_comp] at eq
  exact eq.trans rows

set_option maxHeartbeats 1800000 in
theorem periodCanonicalIdeal_spec (hz : IsPrimitiveRoot ζ p)
    (pres : IsPeriodPresentation ζ F θ A) (R : Matrix (Fin n) (Fin n) ℚ)
    {I : FractionalIdealOf F} (nz : I ≠ 0)
    (span : Submodule.span ℤ (Set.range fun j => θ.equivFun.symm (R j)) = NumberFields.grp I) :
    let C := periodCanonicalIdeal R
    let v (j : Fin n) := θ.equivFun.symm fun k => ((C.2 j k : ℤ) : ℚ) / C.1
    (IsHNF C.2 ∧ IsLeast {d : ℕ | 1 ≤ d ∧ ∀ j, IsIntegral ℤ (d * v j)} C.1) ∧
      Submodule.span ℤ (Set.range v) = NumberFields.grp I := by
  intro C v
  have h := periodCanonicalIdeal_rows (θ := θ) R nz span
  have vs : Submodule.span ℤ (Set.range v) = NumberFields.grp I := h.2
  have integral (d : ℕ) (x : Fin n → ℚ) :
      IsIntegral ℤ (d * θ.equivFun.symm x) ↔ ∀ j, ∃ z : ℤ, (d : ℚ) * x j = z := by
    rw [show (d : F) * θ.equivFun.symm x = θ.equivFun.symm ((d : ℚ) • x) by
      rw [map_smul, Algebra.smul_def, map_natCast]]
    rw [periodIntegralExpansion hz pres]
    simp only [← θ.equivFun_symm_apply]
    constructor
    · rintro ⟨w,eq,_⟩ j
      exact ⟨w j, (congrFun (θ.equivFun.symm.injective eq) j).symm⟩
    · intro ints
      choose w eq using ints
      refine ⟨w, congrArg θ.equivFun.symm (funext fun j => (eq j).symm), ?_⟩
      intro z hz
      have e := θ.equivFun.symm.injective hz
      funext j
      exact_mod_cast (congrFun e j).trans (eq j)
  have integralSpan (f : Fin n → F) (d : ℕ) :
      (∀ y ∈ Submodule.span ℤ (Set.range f), IsIntegral ℤ (d * y)) ↔
        ∀ j, IsIntegral ℤ (d * f j) := by
    refine ⟨fun all j => all _ (Submodule.subset_span ⟨j,rfl⟩), fun all y hy => ?_⟩
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 hy
    rw [Finset.mul_sum]
    exact .sum _ fun j _ => by rw [mul_smul_comm]; exact (all j).zsmul _
  have same (d : ℕ) : (∀ j, IsIntegral ℤ (d * v j)) ↔ R.den ∣ d := by
    rw [← integralSpan v, vs, ← span, integralSpan]
    exact (forall_congr' fun j => integral d (R j)).trans (R.den_dvd_iff_int).symm
  exact ⟨⟨h.1, ⟨⟨Nat.one_le_iff_ne_zero.2 R.den_ne_zero, (same _).2 dvd_rfl⟩,
    fun d hd => Nat.le_of_dvd hd.1 ((same d).1 hd.2)⟩⟩, vs⟩

end PrimeFiltration.OneField
