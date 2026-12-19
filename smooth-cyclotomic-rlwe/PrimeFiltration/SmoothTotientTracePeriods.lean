import PrimeFiltration.SmoothTotientFixedTable
import PrimeFiltration.PrimePowerSamplerWrite

namespace PrimeFiltration

open QL Matrix Module NumberField OneField RankOne

/-- Express the relative trace of a cyclotomic power in a subfield basis. -/
noncomputable def tracePeriod {n d : ℕ} (m : ℕ) [NeZero m] (T : Fin d → Fin d → Fin d → ℚ)
    (A : Matrix (Fin n) (Fin d) ℚ) (j : ℕ) : Fin d → ℚ :=
  let gram := of fun i k => (d : ℚ) * periodNormalizedTrace T (fun l => T l i k)
  gram⁻¹ *ᵥ (Aᵀ *ᵥ fun k => ambientPowerTrace m (k.val+j))

theorem tracePeriod_poly {Γ : Ctx} {m n d j : Γ.ι → ℕ} [∀ i, NeZero (m i)]
    {T : ∀ i, Fin (d i) → Fin (d i) → Fin (d i) → ℚ} {A : ∀ i, Matrix (Fin (n i)) (Fin (d i)) ℚ}
    (hm : PolyU Γ m) (hn : PolyU Γ n) (hd : PolyU Γ d) (hT : Poly Γ T) (hA : Poly Γ A) (hj : Poly Γ j) :
    Poly Γ fun i => tracePeriod (m i) (T i) (A i) (j i) := by
  let ed := PolyEnum.fin hd
  have gram : Poly Γ fun x => of fun i k : Fin (d x) =>
      (d x : ℚ) * periodNormalizedTrace (T x) (fun l => T x l i k) := by
    apply Poly.lam ed
    apply Poly.lam ed.weaken
    apply hd.toPoly.weaken.weaken.rat_natCast.rat_mul
    apply periodNormalizedTrace_poly hd.toPoly.weaken.weaken hT.weaken.weaken
    apply Poly.lam ed.weaken.weaken
    exact ((hT.weaken.weaken.weaken.app Poly.var).app Poly.var.weaken.weaken).app Poly.var.weaken
  have vec : Poly Γ fun i (k : Fin (n i)) => ambientPowerTrace (m i) (k.val+j i) := Poly.lam (PolyEnum.fin hn) (ambientPowerTrace_poly hm.weaken
    (Poly.var.fin_val.nat_add hj.weaken))
  exact Poly.mulVec (QL.Poly.const (1 : ℚ)) gram.matrix_inv (Poly.mulVec (QL.Poly.const (1 : ℚ))
    (Poly.transpose ed hA) vec)

theorem tracePeriod_correct {m d : ℕ} [NeZero m] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {m} ℚ K] {ζ : K} (root : IsPrimitiveRoot ζ m)
    (F : IntermediateField ℚ K) (c : Basis (Fin d) ℚ F)
    {T : Fin d → Fin d → Fin d → ℚ} (hT : IsMultiplicationTable c T)
    {A : Matrix (Fin (root.powerBasis ℚ).dim) (Fin d) ℚ}
    (cols : ∀ i, A.col i = (root.powerBasis ℚ).basis.equivFun (c i : K)) (j : ℕ) :
    tracePeriod m T A j = c.equivFun (Algebra.trace F K (ζ^j)) := by
  let b := root.powerBasis ℚ
  have dim : finrank ℚ F = d := by simpa using finrank_eq_card_basis c
  have gram : (of fun i k => (d : ℚ) * periodNormalizedTrace T (fun l => T l i k)) =
      Algebra.traceMatrix ℚ c := by
    ext i k
    have dec : c.equivFun.symm (fun l => T l i k) = c i * c k := by
      apply c.equivFun.injective
      rw [LinearEquiv.apply_symm_apply]
      exact funext fun l => hT l i k
    have nz : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (dim ▸ (finrank_pos (R := ℚ) (M := F)).ne')
    rw [of_apply, periodNormalizedTrace_eq_of_table hT, dec, tr_apply, dim, Algebra.traceMatrix_apply,
      Algebra.traceForm_apply]
    field_simp
  have rhs : (Aᵀ *ᵥ fun k => ambientPowerTrace m (k.val+j)) =
      Algebra.traceMatrix ℚ c *ᵥ c.equivFun (Algebra.trace F K (ζ^j)) := by
    rw [Algebra.traceMatrix_of_basis_mulVec]
    funext i
    have expand := b.basis.sum_repr (c i : K)
    have tr : Algebra.trace ℚ K ((c i : K) * ζ^j) =
        ∑ k, A k i * ambientPowerTrace m (k.val+j) := by
      conv_lhs => rw [← expand]
      rw [Finset.sum_mul, map_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [smul_mul_assoc, map_smul, smul_eq_mul, ambientPowerTrace_correct root, pow_add,
        b.basis_eq_pow, show b.gen = ζ from root.powerBasis_gen ℚ]
      rw [← show A k i = b.basis.repr (c i : K) k from congrFun (cols i) k]
    change (∑ k, A k i * _) = Algebra.trace ℚ F (_ * _)
    rw [← tr, ← Algebra.trace_trace (S := F)]
    change Algebra.trace ℚ F (Algebra.trace F K (c i • ζ^j)) = _
    rw [map_smul, smul_eq_mul, mul_comm]
  rw [tracePeriod, gram, rhs, mulVec_mulVec, nonsing_inv_mul _ (Algebra.discr_isUnit_of_basis ℚ c),
    one_mulVec]

end PrimeFiltration
