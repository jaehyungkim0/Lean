import SubexponentialFiltration.LiftedResidue
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

namespace SubexponentialFiltration

open Matrix NumberField Module

private theorem isUnit_finite_prod {R ι : Type} [CommMonoid R] (s : Finset ι)
    (f : ι → R) (h : ∀ i ∈ s, IsUnit (f i)) : IsUnit (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).mul (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

/-- Evaluation at roots which are distinct modulo p is injective on
the coefficient vectors, even over the nonreduced ring modulo p^e. -/
theorem liftedVandermonde_injective {p e n : ℕ} [Fact p.Prime] [NeZero (p^e)]
    (he : 0 < e) (a : Fin n → ZMod (p^e))
    (distinct : Function.Injective ((ZMod.castHom (dvd_pow_self p he.ne') (ZMod p)) ∘ a)) :
    Function.Injective (fun v => (vandermonde a).mulVec v) := by
  have unit : IsUnit (vandermonde a).det := by
    rw [det_vandermonde]
    apply isUnit_finite_prod
    intro i _
    apply isUnit_finite_prod
    intro j hj
    apply zmod_unit_of_reduction_ne_zero he
    rw [map_sub,sub_ne_zero]
    exact fun eq => (ne_of_gt (Finset.mem_Ioi.mp hj)) (distinct eq)
  exact mulVec_injective_of_det_mem_nonZeroDivisors unit.mem_nonZeroDivisors

theorem powerBasis_residue_intersection {O : Type} [CommRing O] {p e : ℕ}
    [Fact p.Prime] [NeZero (p^e)] (he : 0 < e) (B : PowerBasis ℤ O)
    (χ : Fin B.dim → O →+* ZMod (p^e))
    (distinct : Function.Injective fun i => (ZMod.castHom (dvd_pow_self p he.ne') (ZMod p)) (χ i B.gen))
    (z : O) :
    (∀ i, χ i z = 0) ↔ ∃ y : O, z = (p^e : ℕ) * y := by
  classical
  constructor
  · intro h
    let c := B.basis.equivFun z
    have expand : (∑ j, c j • B.gen^(j : ℕ)) = z := by
      simpa only [c,← B.basis_eq_pow,Basis.equivFun_symm_apply] using B.basis.equivFun.symm_apply_apply z
    have zero : (vandermonde (fun i => χ i B.gen)).mulVec
        (fun j => (c j : ZMod (p^e))) = 0 := by
      ext i
      rw [← expand] at h
      simpa only [mulVec,dotProduct,vandermonde_apply,map_sum,zsmul_eq_mul,map_mul,map_intCast,map_pow,
        mul_comm (χ i B.gen ^ _) _,Pi.zero_apply] using h i
    have c0 : (fun j => (c j : ZMod (p^e))) = 0 :=
      liftedVandermonde_injective he _ distinct (zero.trans (mulVec_zero _).symm)
    have dvd (j : Fin B.dim) : ((p^e : ℕ) : ℤ) ∣ c j := by
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrFun c0 j)
    choose d hd using dvd
    refine ⟨∑ j, d j • B.gen^(j : ℕ),?_⟩
    calc
      z = ∑ j, c j • B.gen^(j : ℕ) := expand.symm
      _ = (p^e : ℕ) * ∑ j, d j • B.gen^(j : ℕ) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [hd j,mul_zsmul,zsmul_eq_mul,Int.cast_natCast]
  · rintro ⟨y,rfl⟩ i
    rw [map_mul,map_natCast,ZMod.natCast_self,zero_mul]

end SubexponentialFiltration
