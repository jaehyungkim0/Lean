import SubexponentialFiltration.ScheduledChart
import PrimeFiltration.SmoothTotientTowerLine

namespace SubexponentialFiltration

open QL QL.P01 PrimeFiltration OneField NumberField Matrix Module

def writtenAmbientColumns {N n : ℕ} (C : Matrix (Fin N) (Fin n) ℤ) : Fin n → List ℤ :=
  fun i => List.ofFn (C.col i)

noncomputable def writtenUnitCoordinates {n : ℕ} (T : Fin n → Fin n → Fin n → ℚ) : Fin n → ℤ :=
  fun i => (tableUnit T i).num

theorem writtenAmbientColumns_spec {m n : ℕ} [NeZero m]
    {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {m} ℚ K]
    {ζ : K} (root : IsPrimitiveRoot ζ m) {F : IntermediateField ℚ K}
    (B : Basis (Fin n) ℤ (𝓞 F))
    (C : Matrix (Fin (root.powerBasis ℚ).dim) (Fin n) ℤ)
    (cols : ∀ i, (∑ j, (C j i : K)*ζ^j.val) = ((B i : F) : K)) (i : Fin n) :
    RingOfIntegers.mapRingHom F.val.toRingHom (B i) =
      ∑ j ∈ Finset.range (writtenAmbientColumns C i).length,
        ((writtenAmbientColumns C i).getD j 0 : 𝓞 K)*root.toInteger^j := by
  apply RingOfIntegers.ext
  change ((B i : F) : K) = _
  rw [← cols i]
  simp only [map_sum,map_mul,map_intCast,map_pow]
  rw [writtenAmbientColumns,List.length_ofFn,← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j _
  rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact j.isLt),List.getElem_ofFn]
  change (C j i : K)*ζ^j.val = (C j i : K)*((root.toInteger : 𝓞 K) : K)^j.val
  rfl

theorem writtenUnitCoordinates_spec {n : ℕ} {F : Type} [Field F] [NumberField F]
    {θ : Basis (Fin n) ℚ F} {T : Fin n → Fin n → Fin n → ℚ}
    (hT : IsMultiplicationTable θ T) (B : Basis (Fin n) ℤ (𝓞 F))
    (hB : ∀ i, (B i : F) = θ i) :
    writtenUnitCoordinates T = B.equivFun 1 := by
  have unit : tableUnit T = (fun j => (B.equivFun 1 j : ℚ)) := by
    apply θ.equivFun.symm.injective
    rw [tableUnit_correct hT,LinearEquiv.symm_apply_apply,Basis.equivFun_symm_apply]
    have eq := congrArg (fun a : 𝓞 F => (a : F)) (B.equivFun.symm_apply_apply 1)
    rw [Basis.equivFun_symm_apply] at eq
    exact (by simpa only [map_sum,map_zsmul,hB,Int.cast_smul_eq_zsmul,map_one] using eq.symm)
  funext i
  rw [writtenUnitCoordinates,unit,Rat.num_intCast]

end SubexponentialFiltration
