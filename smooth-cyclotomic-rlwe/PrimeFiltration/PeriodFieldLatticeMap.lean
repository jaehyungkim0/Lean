import PrimeFiltration.PeriodTowerFieldPortability
import QL.Lattice.Hermitian.Degree.Transport
import QL.NumberField.Ideal.Iso

namespace PrimeFiltration.OneField

open QL NumberField Module Matrix

variable {F E ι : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    (e : F ≃ₐ[ℚ] E)

noncomputable def periodPlaceEquiv : Place E ≃ Place F where
  toFun v := v.comp e.toRingHom
  invFun v := v.comp e.symm.toRingHom
  left_inv v := RingHom.ext fun x => congrArg v (e.apply_symm_apply x)
  right_inv v := RingHom.ext fun x => congrArg v (e.symm_apply_apply x)

def periodFieldVecMap : (ι → F) →ₛₗ[e.toRingHom] (ι → E) where
  toFun x i := e (x i)
  map_add' x y := funext fun i => e.map_add (x i) (y i)
  map_smul' r x := funext fun i => e.map_mul r (x i)

abbrev periodTransportIntegerEquiv : 𝓞 F ≃+* 𝓞 E := RingOfIntegers.mapRingEquiv e.toRingEquiv

def periodIntegralVecMap : (ι → F) →ₛₗ[(periodTransportIntegerEquiv e).toRingHom] (ι → E) where
  toFun x i := e (x i)
  map_add' x y := funext fun i => e.map_add (x i) (y i)
  map_smul' r x := funext fun i => by
    change e ((r:F)*(x i)) = e (r:F) * e (x i)
    exact e.map_mul _ _

instance periodFieldRingHomSurjective {e : F ≃ₐ[ℚ] E} : RingHomSurjective e.toRingHom := ⟨e.surjective⟩

instance periodIntegralRingHomSurjective {e : F ≃ₐ[ℚ] E} :
    RingHomSurjective (periodTransportIntegerEquiv e).toRingHom := ⟨(periodTransportIntegerEquiv e).surjective⟩

def periodTransportModule (X : Submodule (𝓞 F) (ι → F)) : Submodule (𝓞 E) (ι → E) :=
  X.map (periodIntegralVecMap e)

theorem periodTransportModule_mem {X : Submodule (𝓞 F) (ι → F)} (y : ι → E) :
    y ∈ periodTransportModule e X ↔ (fun i => e.symm (y i)) ∈ X := by
  constructor
  · rintro ⟨z,hz,rfl⟩
    have eq : (fun i => e.symm (periodIntegralVecMap e z i)) = z :=
      funext fun i => e.symm_apply_apply (z i)
    rw [eq]
    exact hz
  · intro hy
    exact ⟨fun i => e.symm (y i),hy,funext fun i => e.apply_symm_apply (y i)⟩

variable [Fintype ι]

noncomputable def periodTransportMetric (h : Metric F ι) : Metric E ι where
  gram v := h.gram (periodPlaceEquiv e v)
  posDef v := h.posDef _
  gram_star v := by
    rw [show periodPlaceEquiv e (star v) = star (periodPlaceEquiv e v) from RingHom.ext fun _ => rfl]
    exact h.gram_star _

noncomputable def periodTransportLattice (U : HermitianLattice F ι) : HermitianLattice E ι :=
  ⟨periodTransportModule e U.carrierModule,U.finitelyGenerated.map _,periodTransportMetric e U.metric⟩

omit [Fintype ι] in
theorem periodTransportMetric_over {h : Metric F ι} {G : Matrix ι ι F} (hG : h.Over G) :
    (periodTransportMetric e h).Over (G.map e) := by
  intro v
  change h.gram (periodPlaceEquiv e v) = (G.map e).map v
  rw [hG (periodPlaceEquiv e v)]
  rfl

end PrimeFiltration.OneField
