import PrimeFiltration.PeriodPseudoBasisPrefix
import QL.Lattice.Hermitian.Metric.Real

namespace PrimeFiltration.OneField

open QL QL.P01 Matrix Module NumberField

/-- Every full lattice with the public written encoding is the lattice of
some internal ideal-and-metric data. The existing written input suffices. -/
theorem periodEncodedLatData_exists {n δ : ℕ} {F : Type} [Field F] [NumberField F]
    (θ : Basis (Fin n) ℚ F) (U : HermitianLattice F (Fin δ)) (x : WrittenLattice n δ)
    (rank : U.rank = δ) (hx : IsEncodingOf θ x U) :
    ∃ V : LatData F (Fin δ), V.lat = U := by
  classical
  let X (i : Fin δ) := U.carrierModule.map (LinearMap.proj i)
  let I i := idealOf (X i)
  have id (i : Fin δ) : (I i : Submodule (𝓞 F) F) = X i :=
    coe_idealOf (U.finitelyGenerated.map _)
  have full : U.span = ⊤ :=
    Submodule.eq_top_of_finrank_eq (rank.trans (by simp [finrank_fintype_fun_eq_card]))
  have nz (i : Fin δ) : I i ≠ 0 := by
    intro zero
    have eq : X i = ⊥ := by rw [← id i, zero, FractionalIdeal.coe_zero]
    have k : U.span ≤ LinearMap.ker (LinearMap.proj i : (Fin δ → F) →ₗ[F] F) := by
      refine Submodule.span_le.2 fun y hy => ?_
      have m : y i ∈ X i := ⟨y,hy,rfl⟩
      rw [eq, Submodule.mem_bot] at m
      exact m
    have a : Pi.single i (1 : F) ∈ U.span := full ▸ Submodule.mem_top
    have e : (Pi.single i (1 : F) : Fin δ → F) i = 0 := k a
    exact one_ne_zero (by simpa only [Pi.single_eq_same] using e)
  have span (i : Fin δ) (a : F) :
      a ∈ X i ↔ a ∈ Submodule.span ℤ (Set.range (idealVector θ x i)) := by
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact (hx.2.1 z).1 hz i
    · intro ha
      refine ⟨Pi.single i a, (hx.2.1 _).2 ?_, ?_⟩
      · intro j
        rcases eq_or_ne j i with rfl | e
        · simpa only [Pi.single_eq_same] using ha
        · rw [Pi.single_eq_of_ne e]
          exact Submodule.zero_mem _
      · change (Pi.single i a : Fin δ → F) i = a
        simp
  let G := x.2.map θ.equivFun.symm
  let V : LatData F (Fin δ) := ⟨I,nz,G,hx.2.2.totPos⟩
  refine ⟨V,HermitianLattice.ext ?_ (Metric.ext ?_)⟩
  · ext y : 1
    change y ∈ directSumOfIdeals I ↔ y ∈ U.carrierModule
    rw [mem_directSumOfIdeals, hx.2.1]
    refine forall_congr' fun i => ?_
    change y i ∈ (I i : Submodule (𝓞 F) F) ↔ _
    rw [id i, span i]
  · exact funext fun v => (hx.2.2 v).symm

end PrimeFiltration.OneField
