import PrimeFiltration.PeriodRelativeInclusion
import QL.Data.Matrix.Linear
import QL.LinAlg.Field.Greedy

namespace PrimeFiltration.OneField

open QL Matrix Module NumberField

/-- Products of a lower rational basis vector and an upper period form
one block per upper period. -/
def periodRelativeBlocks {n m : ℕ} (T : Fin m → Fin m → Fin m → ℚ)
    (E : Matrix (Fin m) (Fin n) ℚ) : Fin (m*n) → Fin m → ℚ :=
  fun a => periodProduct T (Pi.single (finProdFinEquiv.symm a).1 1)
    (E.col (finProdFinEquiv.symm a).2)

/-- Keep an upper period when the first rational vector in its block is
kept by rational elimination. All earlier blocks have already been scanned. -/
noncomputable def periodRelativeSelection {n m : ℕ} [NeZero n]
    (rows : Fin (m*n) → Fin m → ℚ) : Finset (Fin m) :=
  Finset.univ.filter (fun j => finProdFinEquiv (j, (0 : Fin n)) ∈ indepRows ℚ rows)

private theorem periodSpan_products {F L : Type} [Field F] [Field L]
    [Algebra ℚ F] [Algebra ℚ L] [Algebra F L] [IsScalarTower ℚ F L]
    {n : ℕ} (α : Basis (Fin n) ℚ F) (s : Set L) :
    Submodule.span ℚ {x | ∃ a : Fin n, ∃ y ∈ s, x = algebraMap F L (α a) * y} =
      (Submodule.span F s).restrictScalars ℚ := by
  apply le_antisymm
  · apply Submodule.span_le.2
    rintro _ ⟨a,y,hy,rfl⟩
    rw [← Algebra.smul_def (α a) y]
    change α a • y ∈ Submodule.span F s
    exact Submodule.smul_mem _ _ (Submodule.subset_span hy)
  · intro x hx
    let T := Submodule.span ℚ {x | ∃ a : Fin n, ∃ y ∈ s, x = algebraMap F L (α a) * y}
    change x ∈ T
    have e : ∀ c : F, c • x ∈ T := by
      change x ∈ Submodule.span F s at hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
        intro c
        nth_rw 1 [← α.sum_repr c]
        rw [Finset.sum_smul]
        exact Submodule.sum_mem _ fun a _ => by
          rw [smul_assoc]
          exact T.smul_mem ((α.repr c) a) (Submodule.subset_span ⟨a,x,hx,Algebra.smul_def (α a) x⟩)
      | zero => intro c; simp [T]
      | add x z hx hz ix iz => intro c; rw [smul_add]; exact T.add_mem (ix _) (iz _)
      | smul a x hx ix => intro c; rw [smul_smul]; exact ix _
    simpa only [one_smul] using e 1

/-- Rational elimination on the block rows makes the same selections as
linear independence over the lower field. -/
theorem periodRelativeSelection_eq {F L : Type} [Field F] [Field L]
    [Algebra ℚ F] [Algebra ℚ L] [Algebra F L] [IsScalarTower ℚ F L]
    {n m : ℕ} [NeZero n] (α : Basis (Fin n) ℚ F) (β : Basis (Fin m) ℚ L)
    (rows : Fin (m*n) → Fin m → ℚ)
    (spec : ∀ (j : Fin m) (a : Fin n), β.equivFun.symm (rows (finProdFinEquiv (j,a))) =
      algebraMap F L (α a) * β j) :
    periodRelativeSelection rows = indepRows F β := by
  classical
  ext j
  simp only [periodRelativeSelection, Finset.mem_filter, Finset.mem_univ, true_and, mem_indepRows_fin]
  have before (i : Fin m) (a : Fin n) :
      finProdFinEquiv (i,a) < finProdFinEquiv (j, (0 : Fin n)) ↔ i < j := by
    change a.val + n * i.val < 0 + n * j.val ↔ i.val < j.val
    constructor
    · intro h
      by_contra! e
      have := Nat.mul_le_mul_left n e
      omega
    · intro h
      have := Nat.mul_le_mul_left n (Nat.succ_le_of_lt h)
      rw [Nat.mul_succ] at this
      omega
  have image : β.equivFun.symm '' (rows '' Set.Iio (finProdFinEquiv (j,(0 : Fin n)))) =
      {x | ∃ a : Fin n, ∃ y ∈ β '' Set.Iio j, x = algebraMap F L (α a) * y} := by
    ext x
    constructor
    · rintro ⟨_,⟨k,hk,rfl⟩,rfl⟩
      obtain ⟨⟨i,a⟩,rfl⟩ := finProdFinEquiv.surjective k
      exact ⟨a,β i,⟨i,(before i a).1 hk,rfl⟩,spec i a⟩
    · rintro ⟨a,_,⟨i,hi,rfl⟩,rfl⟩
      exact ⟨_,⟨finProdFinEquiv (i,a),(before i a).2 hi,rfl⟩,spec i a⟩
  apply not_congr
  let beforeSpan := Submodule.span ℚ (rows '' Set.Iio (finProdFinEquiv (j,(0 : Fin n))))
  have equiv (z : Fin m → ℚ) : z ∈ beforeSpan ↔
      β.equivFun.symm z ∈ beforeSpan.map β.equivFun.symm.toLinearMap :=
    ⟨fun h => ⟨z,h,rfl⟩, fun ⟨y,hy,hyz⟩ => β.equivFun.symm.injective hyz ▸ hy⟩
  change rows (finProdFinEquiv (j,(0 : Fin n))) ∈ beforeSpan ↔ _
  rw [equiv]
  unfold beforeSpan
  rw [Submodule.map_span]
  change β.equivFun.symm (rows (finProdFinEquiv (j,(0 : Fin n)))) ∈
    Submodule.span ℚ (β.equivFun.symm '' (rows '' Set.Iio (finProdFinEquiv (j,(0 : Fin n))))) ↔ _
  rw [image, periodSpan_products, spec]
  rw [← Algebra.smul_def (α 0) (β j)]
  change α 0 • β j ∈ Submodule.span F (β '' Set.Iio j) ↔ β j ∈ Submodule.span F (β '' Set.Iio j)
  exact Submodule.smul_mem_iff _ (α.ne_zero 0)

end PrimeFiltration.OneField
