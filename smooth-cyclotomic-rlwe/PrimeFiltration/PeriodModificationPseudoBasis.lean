import PrimeFiltration.PeriodPseudoBasisVectorCost
import PrimeFiltration.PeriodModificationCarrierCost

namespace PrimeFiltration.OneField

open QL QL.P01 Matrix Module NumberField
open scoped Pointwise

variable {p n δ : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}

/-- A modification contains the conductor multiple of each coordinate
ideal, so every projected prefix ideal is nonzero. -/
theorem periodModificationPrefixIdeal_ne_zero (hp : 2 < p) (hz : IsPrimitiveRoot ζ p)
    (U : LatData F (Fin δ))
    (S : Submodule (𝓞 F ⧸ periodResiduePrime hp hz F)
      (Residue (periodResiduePrime hp hz F) U.lat.carrierModule)) (i : Fin δ) :
    periodPrefixIdeal (Residue.preimage (periodResiduePrime hp hz F) U.lat.carrierModule S) i ≠ 0 := by
  classical
  let q := periodResiduePrime hp hz F
  let Y := Residue.preimage q U.lat.carrierModule S
  have hpq : (p : 𝓞 F) ∈ q := by
    change periodResidueMap hp hz F (p : 𝓞 F) = 0
    rw [map_natCast, ZMod.natCast_self]
  obtain ⟨a, ha, na⟩ := exists_mem_ne_zero (U.ne i)
  have u : Pi.single i a ∈ U.lat.carrierModule := by
    change Pi.single i a ∈ Submodule.pi Set.univ (fun j => (U.ideal j : Submodule (𝓞 F) F))
    intro j _
    change (Pi.single i a : Fin δ → F) j ∈ (U.ideal j : Submodule (𝓞 F) F)
    rcases eq_or_ne j i with rfl | ne
    · rw [Pi.single_eq_same]
      exact ha
    · simpa only [Pi.single_eq_of_ne ne] using ((U.ideal j : Submodule (𝓞 F) F).zero_mem)
  let z : Fin δ → F := (p : 𝓞 F) • Pi.single i a
  have mem : z ∈ periodPrefix Y (i.val+1) := by
    refine periodPrefix_mem.2 ⟨Residue.smul_le_preimage (Submodule.smul_mem_smul hpq u), ?_⟩
    intro j hj
    have e : j ≠ i := fun e => by subst j; omega
    simp [z, Pi.smul_apply, Pi.single_eq_of_ne e]
  have fg : Y.FG := U.lat.fg_of_le Residue.preimage_le
  have zi : z i ∈ (periodPrefixIdeal Y i : Submodule (𝓞 F) F) := by
    rw [periodPrefixIdeal_eq fg]
    exact ⟨z,mem,rfl⟩
  intro e
  rw [e, FractionalIdeal.coe_zero, Submodule.mem_bot] at zi
  have nz : z i ≠ 0 := by
    simp only [z, Pi.smul_apply, Pi.single_eq_same, Algebra.smul_def, map_natCast]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) na
  exact nz zi

end PrimeFiltration.OneField
