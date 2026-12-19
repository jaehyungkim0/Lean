import PrimeFiltration.SmoothTotientHermitianLattice
import QL.LinAlg.Saturated.Image

namespace PrimeFiltration

open QL NumberField Module
open scoped ComplexOrder

variable {L : Type} [Field L] [NumberField L] [IsCMField L]
    {ι : Type} [Fintype ι] {i : L} (hi : i^2 = -1) (U : HermitianLattice L ι ℂ)
    (G : Matrix ι ι L) (over : ∀ w, U.metric.gram w = G.map w)
local notation "E" => maximalRealSubfield L
local notation "R" => cmRealLattice hi U G over

/-- Restricting a saturated submodule gives an order embedding into the real saturated submodules. -/
noncomputable def cmRealSat : U.Saturated ↪o (R).Saturated := by
  let f := (cmBlockEquiv (ι := ι) hi).symm
  refine OrderEmbedding.ofMapLEIff (fun W => ⟨cmRealModule hi W.1, ?_⟩) ?_
  · have sat : IsSaturated (W.1.restrictScalars (𝓞 E)) (U.carrierModule.restrictScalars (𝓞 E)) E :=
      ⟨W.2.le, fun x hx span => W.2.mem x hx (Submodule.span_le_restrictScalars E L _ span)⟩
    exact sat.linearImage (f := f.toLinearMap) f.injective
  · intro W V
    constructor
    · intro inc x hx
      have mem : f x ∈ cmRealModule hi W.1 := ⟨x, hx, rfl⟩
      have got := (mem_cmRealModule_iff hi V.1 (f x)).mp (inc mem)
      change (cmBlockEquiv hi) ((cmBlockEquiv hi).symm x) ∈ V.1 at got
      rwa [LinearEquiv.apply_symm_apply] at got
    · exact fun inc => Submodule.map_mono inc

/-- Every canonical real term comes from the original CM lattice. -/
theorem cmRealSat_covers (W : (R).Saturated) (term : (R).IsTerm W) :
    W ∈ Set.range (cmRealSat hi U G over) := by
  let e := cmBlockEquiv (ι := ι) hi
  let X := U.carrierModule.restrictScalars (𝓞 E)
  let V := X ⊓ W.1.comap (e.symm.toLinearMap.restrictScalars (𝓞 E))
  have sat : IsSaturated V X E := W.2.inf_comap (f := e.symm.toLinearMap)
  have stable (x : ι → L) (hx : x ∈ V) : i • x ∈ V := by
    have hy : e.symm x ∈ W.1 := hx.2
    have turn := cmRealLattice_term_stable hi U G over W term hy
    have eq : e (blockQuarterTurn (e.symm x)) = i • x := by
      rw [show e (blockQuarterTurn (e.symm x)) = i • e (e.symm x) from cmFromBlocks_quarterTurn hi _,
        e.apply_symm_apply]
    have link : e.symm (i • x) = blockQuarterTurn (e.symm x) := e.symm_apply_eq.mpr eq.symm
    have mem : e.symm (i • x) ∈ W.1 := link ▸ turn
    have inU := (mem_cmRealModule_iff hi U.carrierModule _).mp (W.2.le mem)
    change e (e.symm (i • x)) ∈ U.carrierModule at inU
    rw [e.apply_symm_apply] at inU
    exact ⟨inU, mem⟩
  obtain ⟨Y, ⟨eq, full⟩, _⟩ := saturatedModule_of_generator_stable i
    (adjoin_sqrt_neg_one_of_quadratic E L hi) U.carrierModule V sat.le sat.mem stable
  have sub : Y ≤ U.carrierModule := by
    intro x hx
    exact sat.le (eq ▸ (show x ∈ Y.restrictScalars (𝓞 E) from hx))
  refine ⟨⟨Y, sub, full⟩, Subtype.ext ?_⟩
  change cmRealModule hi Y = W.1
  ext z
  rw [mem_cmRealModule_iff]
  change e z ∈ Y.restrictScalars (𝓞 E) ↔ z ∈ W.1
  rw [eq]
  change (e z ∈ U.carrierModule ∧ e.symm (e z) ∈ W.1) ↔ _
  rw [e.symm_apply_apply]
  exact ⟨And.right, fun hz => ⟨(mem_cmRealModule_iff hi _ _).mp (W.2.le hz), hz⟩⟩

/-- The canonical filtration of the realification is exactly the image of the
canonical filtration over the CM field, with the common translation of slopes. -/
theorem cmRealLattice_filtration (t : ℝ) :
    cmRealSat hi U G over (U.ge t) =
      (R).ge (t + (Real.log (intCovol E) / finrank ℚ E - Real.log (intCovol L) / finrank ℚ L)) := by
  apply canonicalTerm_quadratic_restriction U.degree (R).degree
  · exact fun W => (cmRealLattice_rank_degree hi U G over W.1 (U.fg_of_le W.2.le)).1
  · intro W
    have h := (cmRealLattice_rank_degree hi U G over W.1 (U.fg_of_le W.2.le)).2
    change (R).metric.degree (cmRealModule hi W.1) =
      2 * (U.metric.degree W.1 + _ * (moduleRank W.1 : ℝ))
    rw [h, mul_comm (moduleRank W.1 : ℝ)]
  · exact cmRealSat_covers hi U G over

end PrimeFiltration
