import PrimeFiltration.PeriodFieldLatticeDegree
import QL.Lattice.Hermitian.Filtration.Canonical

namespace PrimeFiltration.OneField

open QL NumberField Module

variable {F E ι : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    (e : F ≃ₐ[ℚ] E)

theorem periodTransportModule_mono {X Y : Submodule (𝓞 F) (ι → F)} :
    periodTransportModule e X ≤ periodTransportModule e Y ↔ X ≤ Y := by
  constructor
  · intro le x hx
    have m : (fun i => e (x i)) ∈ periodTransportModule e X := ⟨x,hx,rfl⟩
    have h := (periodTransportModule_mem e _).1 (le m)
    exact (show (fun i => e.symm (e (x i))) = x from funext fun i => e.symm_apply_apply _ ) ▸ h
  · exact Submodule.map_mono

theorem periodTransportModule_symm (X : Submodule (𝓞 F) (ι → F)) :
    periodTransportModule e.symm (periodTransportModule e X) = X := by
  ext x : 1
  rw [periodTransportModule_mem,periodTransportModule_mem]
  simp only [AlgEquiv.symm_symm,AlgEquiv.symm_apply_apply]

theorem periodTransportModule_span (X : Submodule (𝓞 F) (ι → F)) :
    Submodule.span E (periodTransportModule e X : Set (ι → E)) =
      (Submodule.span F (X : Set (ι → F))).map (periodFieldVecMap e) := by
  rw [Submodule.map_span]
  rfl

theorem periodTransportModule_saturated {X Y : Submodule (𝓞 F) (ι → F)}
    (sat : IsSaturated X Y F) :
    IsSaturated (periodTransportModule e X) (periodTransportModule e Y) E := by
  refine ⟨(periodTransportModule_mono e).2 sat.le,?_⟩
  intro y hy s
  change y ∈ Submodule.span E (periodTransportModule e X : Set (ι → E)) at s
  rw [periodTransportModule_span] at s
  obtain ⟨z,hz,rfl⟩ := s
  apply (periodTransportModule_mem e _).2
  have inv : (fun i => e.symm (periodFieldVecMap e z i)) = z := funext fun i => e.symm_apply_apply _
  rw [inv]
  have yy := (periodTransportModule_mem e _).1 hy
  rw [inv] at yy
  exact sat.mem z yy hz

variable [Fintype ι] (U : HermitianLattice F ι)

noncomputable def periodTransportSat : U.Saturated ≃o (periodTransportLattice e U).Saturated where
  toFun W := ⟨periodTransportModule e W.1,periodTransportModule_saturated e W.2⟩
  invFun W := ⟨periodTransportModule e.symm W.1,by
    have s := periodTransportModule_saturated e.symm W.2
    change IsSaturated _ (periodTransportModule e.symm (periodTransportModule e U.carrierModule)) F at s
    simpa only [periodTransportModule_symm] using s⟩
  left_inv W := Subtype.ext (periodTransportModule_symm e W.1)
  right_inv W := Subtype.ext (periodTransportModule_symm e.symm W.1)
  map_rel_iff' := periodTransportModule_mono e

variable [IsTotallyReal E] [IsTotallyReal F]

noncomputable def periodTransportDegreeIso : Degree.Iso U.degree (periodTransportLattice e U).degree :=
  Degree.Emb.ofSurjective (periodTransportSat e U).toOrderEmbedding (periodTransportSat e U).surjective
    (fun W => (periodTransportModule_rank e (U.fg_of_le W.2.le)).symm)
    (fun W => (periodTransportMetric_degree e U.metric (U.fg_of_le W.2.le)).symm)

theorem periodTransportSat_term (W : U.Saturated) :
    U.IsTerm W ↔ (periodTransportLattice e U).IsTerm (periodTransportSat e U W) := by
  let iso := periodTransportDegreeIso e U
  change U.degree.IsTerm W ↔ (periodTransportLattice e U).degree.IsTerm (iso W)
  rw [Degree.isTerm_iff_lt, Degree.isTerm_iff_lt, iso.muMaxOn_eq, iso.muMinOn_eq, iso.map_bot, iso.map_top]

end PrimeFiltration.OneField
