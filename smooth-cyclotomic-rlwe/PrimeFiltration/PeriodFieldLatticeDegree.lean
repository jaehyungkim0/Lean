import PrimeFiltration.PeriodFieldLatticeMap

namespace PrimeFiltration.OneField

open QL NumberField NumberFields Module

variable {F E ι κ : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    (e : F ≃ₐ[ℚ] E)

theorem periodTransportModule_idealLine (I : FractionalIdealOf F) (x : ι → F) :
    periodTransportModule e (idealLine I x) = idealLine (mapIdeal e I) (periodFieldVecMap e x) := by
  ext y : 1
  rw [periodTransportModule_mem,mem_idealLine,mem_idealLine]
  constructor
  · rintro ⟨a,ha,h⟩
    refine ⟨e a, mem_mapIdeal.2 (by simpa only [e.symm_apply_apply] using ha),?_⟩
    funext i
    have eq := congrArg e (congrFun h i)
    change e (a*x i) = e (e.symm (y i)) at eq
    change e a * e (x i) = y i
    exact (map_mul e a (x i)).symm.trans (eq.trans (e.apply_symm_apply _))
  · rintro ⟨a,ha,h⟩
    refine ⟨e.symm a, mem_mapIdeal.1 ha,?_⟩
    funext i
    have eq := congrArg e.symm (congrFun h i)
    change e.symm (a*e (x i)) = e.symm (y i) at eq
    change e.symm a * x i = e.symm (y i)
    exact (congrArg (e.symm a * ·) (e.symm_apply_apply (x i)).symm).trans
      ((map_mul e.symm a (e (x i))).symm.trans eq)

theorem periodTransportModule_pseudoBasis
    {X : Submodule (𝓞 F) (ι → F)} {I : κ → FractionalIdealOf F} {x : κ → ι → F}
    (b : IsPseudoBasis X I x) :
    IsPseudoBasis (periodTransportModule e X) (fun i => mapIdeal e (I i))
      (fun i => periodFieldVecMap e (x i)) := by
  refine ⟨fun i => mapIdeal_ne_zero e (b.ne i),?_,?_⟩
  · let f : (ι → F) →ₛₗ[e.toRingHom] (ι → E) := periodFieldVecMap e
    have inj : Function.Injective f := fun _ _ h => funext fun i => e.injective (congrFun h i)
    exact b.indep.map_of_surjective_injectiveₛ e f.toAddMonoidHom e.surjective inj
      (fun r z => f.map_smulₛₗ r z)
  · unfold periodTransportModule
    rw [b.eq,Submodule.map_iSup]
    exact iSup_congr fun i => periodTransportModule_idealLine e (I i) (x i)

variable [Fintype ι]

theorem periodTransportModule_rank {X : Submodule (𝓞 F) (ι → F)} (fg : X.FG) :
    moduleRank (periodTransportModule e X) = moduleRank X := by
  obtain ⟨I,x,b⟩ := exists_isPseudoBasis fg
  exact (periodTransportModule_pseudoBasis e b).rk_eq.trans b.rk_eq.symm

theorem periodTransportMetric_gramDet [Fintype κ] [DecidableEq κ]
    (h : Metric F ι) (v : Place E) (x : κ → ι → F) :
    (periodTransportMetric e h).gramDeterminant v (fun i => periodFieldVecMap e (x i)) =
      h.gramDeterminant (periodPlaceEquiv e v) x := rfl

theorem periodTransportMetric_degree [IsTotallyReal F] [IsTotallyReal E]
    (h : Metric F ι) {X : Submodule (𝓞 F) (ι → F)} (fg : X.FG) :
    (periodTransportMetric e h).degree (periodTransportModule e X) = h.degree X := by
  classical
  obtain ⟨I,x,b⟩ := exists_isPseudoBasis fg
  rw [(periodTransportModule_pseudoBasis e b).deg_eq (periodTransportMetric e h),b.deg_eq h]
  simp only [absNorm_mapIdeal, ← e.toLinearEquiv.finrank_eq,mean,periodTransportMetric_gramDet]
  have sums :
      (∑ v : Place E, Real.log (h.gramDeterminant (periodPlaceEquiv e v) x)) =
        ∑ v : Place F, Real.log (h.gramDeterminant v x) :=
    Fintype.sum_equiv (periodPlaceEquiv e) _ _ fun _ => rfl
  rw [sums]

end PrimeFiltration.OneField
