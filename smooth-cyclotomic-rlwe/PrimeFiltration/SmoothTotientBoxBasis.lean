import PrimeFiltration.SmoothTotientSubfieldTable
import QL.P01.Pair.Height

namespace PrimeFiltration

open QL Module NumberField Matrix

/-- Canonical integer basis of a column lattice in rational coordinates. -/
noncomputable def boxRows {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℚ) :=
  rankBasis n (Submodule.span ℤ (Set.range A.col))

theorem boxRows_poly {Γ : Ctx} {n d : Γ.ι → ℕ} {A : ∀ i, Matrix (Fin (n i)) (Fin (d i)) ℚ}
    (hn : PolyU Γ n) (hd : PolyU Γ d) (hA : Poly Γ A) : Poly Γ fun i => boxRows (A i) := by
  apply Poly.rankBasis _ (PolyEnum.fin hn)
  exact Poly.zspan_range (Poly.lam (PolyEnum.fin hn) (QL.Poly.const 0))
    (Poly.transpose (PolyEnum.fin hd) hA) (PolyEnum.fin hd)

/-- In coordinates where every standard unit is integral, the computed Hermite
basis has entries of absolute value at most one. -/
theorem boxRows_bound {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℚ)
    (contains : integerVectors (Fin n) ≤ Submodule.span ℤ (Set.range A.col)) (j i : Fin n) :
    |boxRows A j i| ≤ 1 := by
  let X := Submodule.span ℤ (Set.range A.col)
  have fg : X.FG := Submodule.fg_span (Set.finite_range _)
  by_cases h : j.val < finrank ℤ X
  · change |rankBasis n X j i| ≤ 1
    rw [rankBasis_of_lt h, zgen_rat]
    apply abs_le_of_qcoord
    intro l
    have full (v : Fin n → ℚ) (hv : qcoord v ∈ integerVectors _) : (1 : ℕ) • v ∈ X := by
      rw [one_smul]
      apply contains
      intro k
      obtain ⟨z, hz⟩ := hv (finProdFinEquiv ((Enumeration.equiv (Fin n)).symm k, ⟨0, Nat.one_pos⟩))
      exact ⟨z, (Pair.qcoord_index v k).symm.trans hz⟩
    simpa only [Nat.cast_one] using abs_zBasis_le_of_mul_mem fg Nat.one_pos full ⟨j, h⟩ l
  · change |rankBasis n X j i| ≤ 1
    rw [rankBasis_of_le (Nat.le_of_not_gt h)]
    simp

/-- In a rational integral basis, recover a short integer basis by Hermite
reduction of the given full ring of integers. -/
theorem boxRows_integerBasis {n d : ℕ} {F : Type} [Field F] [NumberField F]
    (v : Basis (Fin n) ℚ F) (integral : ∀ j, IsIntegral ℤ (v j)) (B : Basis (Fin d) ℤ (𝓞 F))
    (A : Matrix (Fin n) (Fin d) ℚ) (cols : ∀ j, A.col j = v.equivFun (B j : F)) :
    ∃ C : Basis (Fin n) ℤ (𝓞 F), (∀ j, v.equivFun (C j : F) = boxRows A j) ∧
      ∀ i j, |boxRows A i j| ≤ 1 := by
  let f := (v.equivFun.toLinearMap.restrictScalars ℤ).comp ((Algebra.linearMap (𝓞 F) F).restrictScalars ℤ)
  have inj : Function.Injective f := fun _ _ e => Subtype.ext (v.equivFun.injective e)
  let X := Submodule.span ℤ (Set.range A.col)
  have rng : X = f.range := by
    rw [← Submodule.map_top, ← B.span_eq, Submodule.map_span, ← Set.range_comp]
    apply congrArg (Submodule.span ℤ)
    exact congrArg Set.range (funext cols)
  let e := (LinearEquiv.ofInjective f inj).trans (LinearEquiv.ofEq _ _ rng.symm)
  have dim : finrank ℤ X = n := by
    rw [← e.finrank_eq, RingOfIntegers.rank, finrank_eq_card_basis v, Fintype.card_fin]
  have fg : X.FG := Submodule.fg_span (Set.finite_range _)
  let gen := rankBasis n X
  have li : LinearIndependent ℤ gen := linearIndependent_rankBasis fg dim
  let c := (Basis.span li).map (LinearEquiv.ofEq _ _ (span_rankBasis fg dim.le))
  refine ⟨c.map e.symm, ?_, ?_⟩
  · intro j
    have h := congrArg Subtype.val (e.apply_symm_apply (c j))
    change f (e.symm (c j)) = _ at h
    exact h.trans (show (c j).val = gen j from Basis.coe_span_apply li j)
  · apply boxRows_bound
    change integerVectors (Fin n) ≤ X
    rw [rng]
    intro x hx
    obtain ⟨z, hz⟩ := mem_integerVectors_iff_ratV.mp hx
    let u (j) : 𝓞 F := ⟨v j, integral j⟩
    refine ⟨∑ j, z j • u j, ?_⟩
    rw [← hz]
    apply v.equivFun.symm.injective
    change v.equivFun.symm (v.equivFun (algebraMap (𝓞 F) F (∑ j, z j • u j))) = _
    rw [LinearEquiv.symm_apply_apply, map_sum, v.equivFun_symm_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_zsmul]
    change z j • v j = (z j : ℚ) • v j
    simp [Algebra.smul_def]

end PrimeFiltration
