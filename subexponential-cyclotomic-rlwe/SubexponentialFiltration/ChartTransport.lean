import SubexponentialFiltration.PlaneMaximum
import QL.Lattice.Hermitian.Degree.Transport

namespace SubexponentialFiltration

open QL Matrix NumberField

theorem square_range_eq_top {F : Type} [Field F] {r : ℕ}
    {A : Matrix (Fin r) (Fin r) F} (hA : Function.Injective A.mulVec) :
    LinearMap.range A.mulVecLin = ⊤ := by
  have unit := Matrix.mulVec_injective_iff_isUnit.mp hA
  have det := (Matrix.isUnit_iff_isUnit_det A).mp unit
  apply LinearMap.range_eq_top.mpr
  intro x
  refine ⟨A⁻¹ *ᵥ x,?_⟩
  change A *ᵥ (A⁻¹ *ᵥ x) = x
  rw [mulVec_mulVec,mul_nonsing_inv _ det,one_mulVec]

theorem planeDegree_pull {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    (M : HermitianLattice F (Fin 2)) {A : Matrix (Fin 2) (Fin 2) F}
    (hA : Function.Injective A.mulVec) : (M.pull A hA).deg = M.deg := by
  rw [M.deg_pull hA,square_range_eq_top hA]
  congr 1
  exact inf_top_eq _

theorem planeMaximum_pull {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    (M : HermitianLattice F (Fin 2)) {A : Matrix (Fin 2) (Fin 2) F}
    (hA : Function.Injective A.mulVec) : planeMaximum (M.pull A hA) = planeMaximum M := by
  obtain ⟨emb,_,_⟩ := M.exists_emb_pull hA
  have e := emb.muMax_eq
  rw [square_range_eq_top hA,HermitianLattice.saturatedCut_top] at e
  unfold planeMaximum
  rw [show (M.pull A hA).muMax = M.muMax from e]

end SubexponentialFiltration
