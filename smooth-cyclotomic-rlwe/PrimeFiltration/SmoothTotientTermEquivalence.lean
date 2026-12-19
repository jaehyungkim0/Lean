import PrimeFiltration.SmoothTotientHermitianExtension

namespace PrimeFiltration

open QL NumberField Module

/-- Canonical terms correspond in their original inclusion order under scalar extension. -/
noncomputable def extendedTermsEquiv {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra F L] {r : ℕ} (U : HermitianLattice F (Fin r) ℂ) :
    {W : U.Saturated // U.IsTerm W} ≃o {W : (U.extend L).Saturated // (U.extend L).IsTerm W} := by
  classical
  let f (W : {W : U.Saturated // U.IsTerm W}) :
      {W : (U.extend L).Saturated // (U.extend L).IsTerm W} :=
    ⟨(U.extend L).ge W.property.choose, W.property.choose, rfl⟩
  have form (W) : (f W).val.val = extendMod L W.val.val := by
    exact (U.ge_extend L _).trans (congrArg (fun V : U.Saturated => extendMod L V.val) W.property.choose_spec.symm)
  have order (X Y) : f X ≤ f Y ↔ X ≤ Y := by
    change (f X).val.val ≤ (f Y).val.val ↔ X.val.val ≤ Y.val.val
    rw [form,form]
    refine ⟨?_,extendMod_mono L⟩
    intro h x hx
    exact (mem_saturated_of_extend_iff L U Y.val (X.val.property.le hx)).mp (h (atPlace_mem_extendMod L hx))
  have inj : Function.Injective f := fun X Y eq =>
    le_antisymm ((order X Y).mp eq.le) ((order Y X).mp eq.ge)
  have sur : Function.Surjective f := by
    rintro ⟨W,t,rfl⟩
    refine ⟨⟨U.ge t,t,rfl⟩, Subtype.ext (Subtype.ext ?_)⟩
    exact (form _).trans (U.ge_extend L t).symm
  exact ⟨Equiv.ofBijective f ⟨inj,sur⟩, order _ _⟩

/-- The order isomorphism acts by extending the original submodule. -/
theorem extendedTermsEquiv_apply {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra F L] {r : ℕ} (U : HermitianLattice F (Fin r) ℂ) (W : {W : U.Saturated // U.IsTerm W}) :
    (extendedTermsEquiv (L := L) U W).val.val = extendMod L W.val.val := by
  change ((U.extend L).ge W.property.choose).val = _
  rw [U.ge_extend L]
  exact congrArg (fun V : U.Saturated => extendMod L V.val) W.property.choose_spec.symm

/-- Canonical terms of a CM lattice and of its real block lattice correspond in inclusion order. -/
noncomputable def cmTermsEquiv {L : Type} [Field L] [NumberField L] [IsCMField L]
    {r : ℕ} {u : L} (hu : u^2 = -1) (U : HermitianLattice L (Fin r) ℂ) (G : Matrix (Fin r) (Fin r) L)
    (over : ∀ w, U.metric.gram w = G.map w) :
    let R := cmRealLattice hu U G over
    {W : U.Saturated // U.IsTerm W} ≃o {W : R.Saturated // R.IsTerm W} := by
  intro R
  let e := cmRealSat hu U G over
  let shift := Real.log (intCovol (maximalRealSubfield L)) / finrank ℚ (maximalRealSubfield L) -
    Real.log (intCovol L) / finrank ℚ L
  have eq (t) : e (U.ge t) = R.ge (t + shift) := cmRealLattice_filtration hu U G over t
  let f (W : {W : U.Saturated // U.IsTerm W}) : {W : R.Saturated // R.IsTerm W} :=
    ⟨e W.val, W.property.choose + shift, (congrArg e W.property.choose_spec).trans (eq _)⟩
  have inj : Function.Injective f := fun _ _ h => Subtype.ext (e.injective (congrArg Subtype.val h))
  have sur : Function.Surjective f := by
    rintro ⟨W,t,rfl⟩
    refine ⟨⟨U.ge (t-shift),t-shift,rfl⟩,Subtype.ext ?_⟩
    exact (eq _).trans (congrArg R.ge (sub_add_cancel t shift))
  exact ⟨Equiv.ofBijective f ⟨inj,sur⟩, e.le_iff_le⟩

/-- Pulling back a real term through the block embedding tests membership in the corresponding input term. -/
theorem hermitianTermsEquiv_mem {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra F L] [IsCMField L] {r : ℕ} {u : L} (hu : u^2 = -1) (U : HermitianLattice F (Fin r) ℂ)
    (G : Matrix (Fin r) (Fin r) L) (over : ∀ w, (U.extend L).metric.gram w = G.map w)
    (W : {W : U.Saturated // U.IsTerm W}) {x : Fin r → F} (hx : x ∈ U.carrierModule) :
    let e := (extendedTermsEquiv (L := L) U).trans (cmTermsEquiv hu (U.extend L) G over)
    cmBlockVector u (atPlace (algebraMap F L) x) ∈ (e W).val.val ↔ x ∈ W.val.val := by
  intro e
  let V := extendedTermsEquiv (L := L) U W
  change (cmBlockEquiv hu).symm (atPlace (algebraMap F L) x) ∈ cmRealModule hu V.val.val ↔ _
  rw [mem_cmRealModule_iff]
  change (cmBlockEquiv hu) ((cmBlockEquiv hu).symm _) ∈ V.val.val ↔ _
  rw [LinearEquiv.apply_symm_apply,extendedTermsEquiv_apply]
  exact mem_saturated_of_extend_iff L U W.val hx

end PrimeFiltration
