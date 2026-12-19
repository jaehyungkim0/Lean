import PrimeFiltration.SmoothTotientShortColumns

namespace PrimeFiltration

open QL Module Matrix NumberField

/-- Compute a short integral basis of a generator-defined subfield. Each row
is expressed in the original ambient power coordinates. -/
noncomputable def shortFieldRows (m n : ℕ) [NeZero m] (gs : List ℕ) :=
  let A := integerBasisColumns (fixedIntegerRows m n gs)
  let T := fixedProductTable m n gs
  let P := fun j : Fin n => tracePeriod m T A j.val
  fun i => A *ᵥ shortColumnRows P i

theorem shortFieldRows_poly {Γ : Ctx} {m n : Γ.ι → ℕ} [∀ i, NeZero (m i)] {gs : Γ.ι → List ℕ}
    (hm : PolyU Γ m) (hn : PolyU Γ n) (hgs : Poly Γ gs) : Poly Γ fun i => shortFieldRows (m i) (n i) (gs i) := by
  let rows := fixedIntegerRows_poly hm hn hgs
  let A := integerBasisColumns_poly hn rows
  let T := fixedProductTable_poly hm hn hgs
  let en := PolyEnum.fin hn
  have P : Poly Γ fun x (j : Fin (n x)) => tracePeriod (m x) (fixedProductTable (m x) (n x) (gs x))
      (integerBasisColumns (fixedIntegerRows (m x) (n x) (gs x))) j.val := Poly.lam en (tracePeriod_poly hm.weaken hn.weaken rows.un_length.weaken T.weaken A.weaken Poly.var.fin_val)
  let cp := shortColumnRows_poly hn rows.un_length P
  exact Poly.lam cp.enum_of_fun (Poly.mulVec (QL.Poly.const (1 : ℚ)) A.weaken (cp.weaken.app Poly.var))

theorem shortFieldRows_spec {m : ℕ} [NeZero m] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {m} ℚ K] {ζ : K} (root : IsPrimitiveRoot ζ m) (gs : List (ZMod m)ˣ) :
    let F := cyclotomicFixedField K gs
    let b := root.powerBasis ℚ
    let exps := gs.map fun u => u.val.val
    let rows := fixedIntegerRows m b.dim exps
    let A := integerBasisColumns rows
    let P := fun j : Fin b.dim => tracePeriod m (fixedProductTable m b.dim exps) A j.val
    ∃ C : Basis (Fin (finrank ℚ (Submodule.span ℚ (Set.range P)))) ℤ (𝓞 F),
      (∀ j, b.basis.equivFun (((C j : 𝓞 F) : F) : K) = shortFieldRows m b.dim exps j) ∧
      ∀ j (w : InfinitePlace F), w (C j : F) ≤ m := by
  intro F b exps rows A P
  obtain ⟨B, cols⟩ := fixedIntegerRows_basis root gs
  let c := B.localizationLocalization ℚ (nonZeroDivisors ℤ) F
  have same (j) : (B j : F) = c j := (Basis.localizationLocalization_apply ..).symm
  have col (j) : A.col j = b.basis.equivFun (c j : K) := same j ▸ cols j
  have T : IsMultiplicationTable c (fixedProductTable m b.dim exps) :=
    subfieldProductTable_correct b.basis c F.val (ambientProductTable_correct root) col
  have per (j : Fin b.dim) : P j = c.equivFun (Algebra.trace F K (ζ^j.val)) :=
    tracePeriod_correct root F c T col _
  have power (j : Fin b.dim) : b.basis j = ζ^j.val := by
    change (root.powerBasis ℚ).basis j = _
    rw [PowerBasis.basis_eq_pow, root.powerBasis_gen ℚ]
  let f := c.equivFun.toLinearMap.comp ((Algebra.trace F K).restrictScalars ℚ)
  have rr : Set.range P = f '' Set.range b.basis := by
    rw [← Set.range_comp]
    exact congrArg Set.range (funext fun j => (per j).trans (by change _ = c.equivFun (Algebra.trace F K (b.basis j)); rw [power]))
  have span : Submodule.span ℚ (Set.range P) = ⊤ := by
    rw [rr, ← f.map_span, b.basis.span_eq, Submodule.map_top, LinearMap.range_eq_top]
    exact c.equivFun.surjective.comp (Algebra.trace_surjective F K)
  have decode j : c.equivFun.symm (P j) = Algebra.trace F K (ζ^j.val) := by rw [per, LinearEquiv.symm_apply_apply]
  have int j : IsIntegral ℤ (c.equivFun.symm (P j)) := decode j ▸ Algebra.isIntegral_trace ((root.isIntegral (NeZero.pos m)).pow _)
  have short (j) (w : InfinitePlace F) : w (c.equivFun.symm (P j)) ≤ finrank F K := by
    let : Algebra F ℂ := w.embedding.toAlgebra
    rw [decode, ← InfinitePlace.norm_embedding_eq]
    change ‖algebraMap F ℂ (Algebra.trace F K (ζ^j.val))‖ ≤ _
    rw [trace_eq_sum_embeddings ℂ]
    have norm (σ : K →ₐ[F] ℂ) : ‖σ (ζ^j.val)‖ = 1 := by
      have eq : (σ ζ)^m = 1 := by rw [← map_pow, root.pow_eq_one, map_one]
      rw [map_pow, norm_pow, Complex.norm_eq_one_of_pow_eq_one eq (NeZero.ne m), one_pow]
    exact (norm_sum_le _ _).trans_eq (by simp only [norm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, AlgHom.card])
  obtain ⟨C, computed, small⟩ := shortColumnRows_spec c B same P span int short
  refine ⟨C, fun j => ?_, fun j w => (small j w).trans ?_⟩
  · change _ = A *ᵥ shortColumnRows P j
    rw [← computed]
    have mat : A = LinearMap.toMatrix c b.basis F.val.toLinearMap := by
      ext i j
      rw [LinearMap.toMatrix_apply]
      exact congrFun (col j) i
    rw [mat]
    exact (F.val.toLinearMap.toMatrix_mulVec_repr c b.basis (C j : F)).symm
  · have count : rows.length = finrank ℚ F := by simpa using (finrank_eq_card_basis c).symm
    have eq := finrank_mul_finrank ℚ F K
    rw [IsCyclotomicExtension.Rat.finrank m K] at eq
    exact_mod_cast (count ▸ eq.le.trans (Nat.totient_le m))

end PrimeFiltration
