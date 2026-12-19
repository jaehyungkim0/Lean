import PrimeFiltration.SmoothTotientTowerMachineStage

namespace PrimeFiltration

open QL QL.P01 QL.Boot QL.Approx Matrix Module NumberField OneField

namespace SmoothTowerOrigin

noncomputable def integralCoordinates (x : SmoothTowerOrigin) (j : ℕ) :
    Matrix (Fin (x.primitive.powerBasis ℚ).dim) (Fin (x.index j+1)) ℤ :=
  (x.coordinates j).map Rat.num

theorem integralCoordinates_eq (x : SmoothTowerOrigin) (j : ℕ) :
    (x.integralCoordinates j).map (Int.cast : ℤ → ℚ) = x.coordinates j := by
  ext i k
  have int : IsIntegral ℤ ((x.basis j k : x.field j) : x.Ambient) :=
    (RingOfIntegers.isIntegral_coe (x.basis j k)).map (x.field j).val.toRingHom.toIntAlgHom
  obtain ⟨z,eq⟩ := (integral_iff_integerPowerCoords x.primitive _).1 int
  have coord := congrFun ((x.basis_coordinates j k).trans eq) i
  change x.coordinates j i k = (z i : ℚ) at coord
  change (Rat.num (x.coordinates j i k) : ℚ) = _
  rw [coord, Rat.num_intCast]

theorem integralCoordinates_spec (x : SmoothTowerOrigin) (j : ℕ) (k : Fin (x.index j+1)) :
    ∑ i, (x.integralCoordinates j i k : x.Ambient) * x.generator^i.val = ((x.basis j k : x.field j) : x.Ambient) := by
  let b := (x.primitive.powerBasis ℚ).basis
  have eq := congrArg b.equivFun.symm (x.basis_coordinates j k)
  rw [LinearEquiv.symm_apply_apply, Basis.equivFun_symm_apply] at eq
  rw [← eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  have coord : ((x.integralCoordinates j i k : ℤ) : ℚ) = x.coordinates j i k :=
    congrFun (congrFun (x.integralCoordinates_eq j) i) k
  change _ = x.coordinates j i k • b i
  rw [show b i = x.generator^i.val from
    (PowerBasis.basis_eq_pow ..).trans (congrArg (· ^ i.val) (x.primitive.powerBasis_gen ℚ))]
  symm
  calc
    _ = algebraMap ℚ x.Ambient (x.coordinates j i k) * x.generator^i.val :=
      Algebra.smul_def (x.coordinates j i k) (x.generator^i.val)
    _ = _ := by rw [← coord, map_intCast]

end SmoothTowerOrigin

end PrimeFiltration
