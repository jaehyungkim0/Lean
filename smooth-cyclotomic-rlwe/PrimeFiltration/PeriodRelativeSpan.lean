import PrimeFiltration.PeriodRelativeMultiply

namespace PrimeFiltration.OneField

open QL Matrix Module NumberField

variable {F L I J A : Type} [Field F] [Field L] [NumberField F] [NumberField L]
  [Algebra F L] [Fintype I] [Fintype J] [Fintype A] [IsTotallyReal F] [IsTotallyReal L]

/-- The upper-field span of a child submodule in restriction coordinates. -/
noncomputable def periodRelativeSpan (β : Basis J F (I → L))
    (Y : Submodule (𝓞 F) (J → F)) : Submodule L (I → L) :=
  Submodule.span L (β.equivFun.symm '' (Y : Set (J → F)))

omit [NumberField F] [NumberField L] [Fintype I] [IsTotallyReal F] [IsTotallyReal L] in
/-- The relative basis multiples generate the upper-field span over the
lower field. This is the inclusion used to saturate the images. -/
theorem periodRelativeSpan_le (β : Basis J F (I → L)) (b : Basis A F L)
    (Y : Submodule (𝓞 F) (J → F)) (T : Submodule F (J → F))
    (images : ∀ a y, y ∈ Y → mulMat β (b a) *ᵥ y ∈ T) :
    resSpace β (periodRelativeSpan β Y) ≤ T := by
  classical
  rintro _ ⟨x,hx,rfl⟩
  change β.equivFun x ∈ T
  have e : ∀ a : L, β.equivFun (a • x) ∈ T := by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨y,hy,rfl⟩ := hx
      intro a
      rw [← b.sum_repr a, Finset.sum_smul, map_sum]
      apply Submodule.sum_mem
      intro i _
      rw [Algebra.smul_def ((b.repr a) i) (b i), mul_smul, algebraMap_smul, map_smul, ← mulMat_mulVec,
        LinearEquiv.apply_symm_apply]
      exact T.smul_mem _ (images i y hy)
    | zero => intro a; simp
    | add x z hx hz ix iz => intro a; rw [smul_add, map_add]; exact T.add_mem (ix _) (iz _)
    | smul a x hx ix => intro c; rw [smul_smul]; exact ix _
  simpa only [one_smul] using e 1

/-- The saturated upper-field span of a high-slope child submodule still
has high slope after restriction, with loss at most the log of the
uniform bound on the relative-basis multiplications. -/
theorem periodRelativeSpan_muMin (β : Basis J F (I → L)) (b : Basis A F L)
    (M : HermitianLattice L I) (G : Matrix I I L) (hG : M.metric.Over G)
    (Y : (periodRelativeRestriction β M G hG).Saturated) {t C : ℝ}
    (source : (t : EReal) ≤ Y.asLattice.muMin) (Cpos : 0 < C)
    (bint : ∀ i, IsIntegral ℤ (b i)) (bnd : ∀ i (w : Place L), |w (b i)| ≤ C) :
    let Z := M.saturatedCut (periodRelativeSpan β Y.1)
    let hZ : Z.asLattice.metric.Over G := hG
    ((t - Real.log C : ℝ) : EReal) ≤ (periodRelativeRestriction β Z.asLattice G hZ).muMin := by
  classical
  intro Z hZ
  let Z' := periodRelativeRestriction β Z.asLattice G hZ
  let c := t - Real.log C
  let W := Z'.ge c
  let Q := Z'.quotient W
  let B := quotientMatrix W.span
  have maps (i : A) : Y.asLattice.MapsTo (mulMat β (b i)) Z' := by
    intro y hy
    obtain ⟨x,rfl⟩ := β.equivFun.surjective y
    rw [mulMat_mulVec]
    apply (equivFun_mem_resMod β).2
    change b i • x ∈ M.intersection (periodRelativeSpan β Y.1)
    exact ⟨M.carrierModule.smul_mem (⟨b i,bint i⟩ : 𝓞 L)
      ((equivFun_mem_resMod β).1 (Y.2.le hy)),
      (periodRelativeSpan β Y.1).smul_mem _ (Submodule.subset_span ⟨_,hy,by simp⟩)⟩
  have images (i : A) (y : J → F) (hy : y ∈ Y.1) : mulMat β (b i) *ᵥ y ∈ W.1 := by
    have localNorm := periodRelativeRestriction_mul_opLe β M Z.asLattice G hG hZ
      (b i) Cpos.le (bnd i)
    have bound : Y.asLattice.OpLe (B * mulMat β (b i)) Q.metric (fun _ => C) := by
      intro v x hx
      rw [Matrix.map_mul, ← mulVec_mulVec]
      exact (Z'.metric.normOver_pushForward_le (quotientMatrix_surjective _) v _).trans
        (localNorm v x (spanAt_mono Y.2.le v hx))
    have zero := Y.asLattice.eq_zero_of_slopes (M' := Q) (A := B * mulMat β (b i))
      (fun x hx => ⟨_, maps i x hx, mulVec_mulVec _ _ _⟩) (fun _ => Cpos) bound source
      ((Z'.eq_ge_iff W).1 rfl).2 (by simp) y hy
    rw [← mulVec_mulVec] at zero
    exact W.2.mem _ (maps i y hy) ((ker_quotientMatrix _).le zero)
  have spanLe : Z'.span ≤ W.span := by
    have sub : Z.asLattice.span ≤ periodRelativeSpan β Y.1 := by
      rw [show Z.asLattice.span = Submodule.span L (M.intersection (periodRelativeSpan β Y.1) : Set (I → L)) from rfl,
        M.span_intersection]
      exact inf_le_right
    have res : Z'.span = resSpace β Z.asLattice.span := span_resMod β _
    rw [res]
    exact (Submodule.map_mono (Submodule.restrictScalars_mono F sub)).trans
      (periodRelativeSpan_le β b Y.1 W.span (fun i y hy => Submodule.subset_span (images i y hy)))
  have topW : W = ⊤ := top_unique (fun x hx => W.2.mem x hx (spanLe (Submodule.subset_span hx)))
  change (c : EReal) ≤ Z'.degree.muMinOn ⊥ ⊤
  exact topW ▸ Z'.degree.le_muMinOn_ge c

end PrimeFiltration.OneField
