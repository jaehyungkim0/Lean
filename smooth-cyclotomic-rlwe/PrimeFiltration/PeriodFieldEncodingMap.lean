import PrimeFiltration.PeriodFieldSaturatedMap
import PrimeFiltration.PeriodExactOutput

namespace PrimeFiltration.OneField

open QL QL.P01 NumberField Module Matrix

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    (e : F ≃ₐ[ℚ] E) {n δ : ℕ} (θ : Basis (Fin n) ℚ F) (x : WrittenLattice n δ)

theorem periodMappedBasis_read (v : Fin n → ℚ) :
    (θ.map e.toLinearEquiv).equivFun.symm v = e (θ.equivFun.symm v) := by
  simp only [Basis.equivFun_symm_apply,Basis.map_apply,map_sum,map_rat_smul]
  rfl

theorem periodMappedBasis_idealVector (i : Fin δ) (j : Fin n) :
    idealVector (θ.map e.toLinearEquiv) x i j = e (idealVector θ x i j) :=
  periodMappedBasis_read e θ _

theorem periodMappedBasis_rowVector (row : List ℤ) :
    rowVector (θ.map e.toLinearEquiv) x row = periodFieldVecMap e (rowVector θ x row) := by
  funext i
  simp only [rowVector,periodMappedBasis_idealVector]
  change (∑ j : Fin n, row.getD (i*n+j) 0 • e (idealVector θ x i j)) =
    e (∑ j : Fin n, row.getD (i*n+j) 0 • idealVector θ x i j)
  simp only [map_sum,map_zsmul]

set_option maxHeartbeats 1200000 in
theorem periodTransportEncoding {U : HermitianLattice F (Fin δ)} (h : IsEncodingOf θ x U) :
    IsEncodingOf (θ.map e.toLinearEquiv) x (periodTransportLattice e U) := by
  have integral (a : F) : IsIntegral ℤ (e a) ↔ IsIntegral ℤ a :=
    isIntegral_algHom_iff e.toRingHom.toIntAlgHom e.injective
  refine ⟨fun i => ⟨(h.1 i).1,?_⟩,fun y => ?_,?_⟩
  · have dEq : {d : ℕ | 1 ≤ d ∧ ∀ j, IsIntegral ℤ (d * idealVector (θ.map e.toLinearEquiv) x i j)} =
        {d : ℕ | 1 ≤ d ∧ ∀ j, IsIntegral ℤ (d * idealVector θ x i j)} := by
      ext d
      refine and_congr_right fun _ => forall_congr' fun j => ?_
      rw [periodMappedBasis_idealVector e θ x]
      have v : (d:E)*e (idealVector θ x i j) = e ((d:F)*idealVector θ x i j) := by simp
      rw [v]
      exact integral _
    rw [dEq]
    exact (h.1 i).2
  · change y ∈ periodTransportModule e U.carrierModule ↔ _
    rw [periodTransportModule_mem, h.2.1]
    refine forall_congr' fun i => ?_
    let f : F →ₗ[ℤ] E := e.toRingEquiv.toAddEquiv.toIntLinearEquiv.toLinearMap
    have span :
        (Submodule.span ℤ (Set.range (idealVector θ x i))).map f =
          Submodule.span ℤ (Set.range (idealVector (θ.map e.toLinearEquiv) x i)) := by
      rw [Submodule.map_span, ← Set.range_comp]
      congr 1
    rw [← span]
    refine ⟨fun w => ⟨e.symm (y i),w,e.apply_symm_apply _⟩,?_⟩
    rintro ⟨a,ha,eq⟩
    change e a = y i at eq
    rw [← eq,e.symm_apply_apply]
    exact ha
  · change (periodTransportMetric e U.metric).Over (x.2.map (θ.map e.toLinearEquiv).equivFun.symm)
    have map := periodTransportMetric_over e h.2.2
    have same : (x.2.map θ.equivFun.symm).map e = x.2.map (θ.map e.toLinearEquiv).equivFun.symm := by
      ext i j
      exact (periodMappedBasis_read e θ (x.2 i j)).symm
    exact same ▸ map

def periodVecZ (e : F ≃ₐ[ℚ] E) : (Fin δ → F) →ₗ[ℤ] (Fin δ → E) where
  toFun x i := e (x i)
  map_add' x y := funext fun i => map_add e (x i) (y i)
  map_smul' a x := funext fun i => map_zsmul e a (x i)

theorem periodTransportGenerate {U : HermitianLattice F (Fin δ)}
    (W : U.Saturated) (rows : List (List ℤ)) :
    Generate θ x rows W ↔ Generate (θ.map e.toLinearEquiv) x rows (periodTransportSat e U W) := by
  let f : (Fin δ → F) →ₗ[ℤ] (Fin δ → E) := periodVecZ e
  have inj : Function.Injective f := fun _ _ hh => funext fun i => e.injective (congrFun hh i)
  let setF : Set (Fin δ → F) := {y | y ∈ rows.map (rowVector θ x)}
  let setE : Set (Fin δ → E) := {y | y ∈ rows.map (rowVector (θ.map e.toLinearEquiv) x)}
  have sr : f '' setF = setE := by
    ext y
    simp only [Set.mem_image, setF,setE,Set.mem_ofPred_eq,List.mem_map]
    refine ⟨?_,?_⟩
    · rintro ⟨_,⟨r,hr,rfl⟩,rfl⟩
      exact ⟨r,hr,periodMappedBasis_rowVector e θ x r⟩
    · rintro ⟨r,hr,rfl⟩
      exact ⟨rowVector θ x r,⟨r,hr,rfl⟩,(periodMappedBasis_rowVector e θ x r).symm⟩
  have sr' : (Submodule.span ℤ setF).map f = Submodule.span ℤ setE := by rw [Submodule.map_span,sr]
  change W.1.restrictScalars ℤ = Submodule.span ℤ setF ↔
    (periodTransportModule e W.1).restrictScalars ℤ = Submodule.span ℤ setE
  change _ ↔ (W.1.restrictScalars ℤ).map f = Submodule.span ℤ setE
  rw [← sr']
  exact (Submodule.map_injective_of_injective inj).eq_iff.symm

end PrimeFiltration.OneField
