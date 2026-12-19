import PrimeFiltration.PeriodImprovementWrittenShear
import PrimeFiltration.PeriodNormReindex

namespace PrimeFiltration.OneField
open QL QL.Descent Matrix NumberField Module
open scoped MatrixOrder

variable {E I J : Type} [Field E] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

omit [DecidableEq I] [DecidableEq J] in
theorem periodMatrixVector_reindex (e : J ≃ I) (P : Matrix I I E) (χ : I → E) :
    P.submatrix e e *ᵥ (χ ∘ e) = (P *ᵥ χ) ∘ e := by
  rw [Matrix.submatrix_mulVec_equiv, Function.comp_assoc, e.self_comp_symm, Function.comp_id]

omit [DecidableEq I] [DecidableEq J] in
theorem periodDot_reindex (e : J ≃ I) (χ ξ : I → E) :
    (χ ∘ e) ⬝ᵥ (ξ ∘ e) = χ ⬝ᵥ ξ :=
  e.sum_comp (fun i => χ i * ξ i)

theorem periodAxis_reindex (e : J ≃ I) (P : Matrix I I E) (χ : I → E) :
    axis (P.submatrix e e) (χ ∘ e) = axis P χ ∘ e := by
  change axis (P.reindex e.symm e.symm) (χ ∘ e) = axis P χ ∘ e
  unfold axis
  rw [inv_reindex]
  change (((χ ∘ e) ⬝ᵥ (P⁻¹).submatrix e e *ᵥ (χ ∘ e))⁻¹ •
      (P⁻¹).submatrix e e *ᵥ (χ ∘ e)) = _
  rw [periodMatrixVector_reindex, periodDot_reindex]
  rfl

theorem periodAxisVal_reindex (e : J ≃ I) (P : Matrix I I E) (χ : I → E) :
    axisVal (P.submatrix e e) (χ ∘ e) = axisVal P χ := by
  unfold axisVal
  rw [periodAxis_reindex, periodMatrixVector_reindex, periodDot_reindex]

theorem periodCirc_reindex (e : J ≃ I) (P : Matrix I I E) (χ ξ : I → E) :
    circ (P.submatrix e e) (χ ∘ e) (ξ ∘ e) = circ P χ ξ ∘ e := by
  unfold circ
  rw [periodAxis_reindex, periodDot_reindex]
  rfl

variable [NumberField E]

theorem periodShearWidth_reindex (e : J ≃ I) (p : ℕ) (G : Matrix I I E) (χ : I → E) :
    periodShearWidth p (G.submatrix e e) (χ ∘ e) = (periodShearWidth p G χ).submatrix e e := by
  change stretch ((periodShearBase p G).submatrix e e) (χ ∘ e) (periodShearVariance p (finrank ℚ E) : E) =
    (stretch (periodShearBase p G) χ (periodShearVariance p (finrank ℚ E) : E)).submatrix e e
  unfold stretch
  rw [periodAxisVal_reindex]
  rfl

theorem periodReindexIntegral (S : NLat E I) (e : J ≃ I) {q : Matrix I I E}
    (hq : S.HasIntegralValues q) : (reindexNLat S e).HasIntegralValues (q.submatrix e e) := by
  intro u hu v hv
  have u' := (HermitianLattice.mem_reindex S.toHermitianLattice).1 hu
  have v' := (HermitianLattice.mem_reindex S.toHermitianLattice).1 hv
  have eq := periodDot_reindex e (u ∘ e.symm)
    (q *ᵥ (v ∘ e.symm))
  rw [← periodMatrixVector_reindex, Function.comp_assoc, e.symm_comp_self, Function.comp_id,
    Function.comp_assoc, e.symm_comp_self, Function.comp_id] at eq
  exact eq ▸ hq _ u' _ v'

omit [NumberField E] in
theorem periodReindexTrace (e : J ≃ I) (A B : Matrix I I E) (v : Place E) :
    ((((A.submatrix e e).map v)⁻¹ * (B.submatrix e e).map v).trace) =
      (((A.map v)⁻¹ * B.map v).trace) := by
  change ((((A.map v).reindex e.symm e.symm)⁻¹ * ((B.map v).reindex e.symm e.symm)).trace) = _
  rw [inv_reindex]
  change (((A.map v)⁻¹).submatrix e e * (B.map v).submatrix e e).trace = _
  rw [submatrix_mul_equiv]
  exact e.sum_comp (fun i => (((A.map v)⁻¹ * B.map v) i i))


theorem periodSharpBasis_unreindex {ι : Type} (S : NLat E I) (e : J ≃ I) {b : ι → J → E}
    (basis : IsZBasis (sharpMod (reindexNLat S e).carrierModule) b) :
    IsZBasis (sharpMod S.carrierModule) (fun j => b j ∘ e.symm) := by
  let f := LinearEquiv.funCongrLeft ℤ E e.symm
  let fQ := LinearEquiv.funCongrLeft ℚ E e.symm
  have linearly : LinearIndependent ℚ (fun j => b j ∘ e.symm) :=
    basis.indep.map' fQ.toLinearMap fQ.ker
  refine ⟨linearly, ?_⟩
  have setEq : Set.range (fun j => b j ∘ e.symm) = f '' Set.range b := by
    change Set.range ((fun x : J → E => x ∘ e.symm) ∘ b) =
      (fun x : J → E => x ∘ e.symm) '' Set.range b
    exact Set.range_comp _ _
  unfold spannedLattice
  rw [setEq]
  change Submodule.span ℤ (f.toLinearMap '' Set.range b) = _
  rw [← Submodule.map_span]
  have hb : Submodule.span ℤ (Set.range b) = (sharpMod (reindexNLat S e).carrierModule).restrictScalars ℤ :=
    basis.spannedLattice_eq
  rw [hb]
  apply Submodule.ext
  intro x
  rw [Submodule.mem_map]
  have small (u : J → E) : u ∈ sharpMod (reindexNLat S e).carrierModule ↔ u ∘ e.symm ∈ sharpMod S.carrierModule := by
    rw [sharpMod_eq, sharpMod_eq, (reindexNLat S e).mod_eq, S.mod_eq, idealSmul_idealPi, idealSmul_idealPi]
    simp only [mem_directSumOfIdeals, Function.comp_apply]
    change (∀ j, u j ∈ sharp E * S.ideal (e j)) ↔
      ∀ i, u (e.symm i) ∈ sharp E * S.ideal i
    exact ⟨fun h i => by simpa only [e.apply_symm_apply] using h (e.symm i),
      fun h j => by simpa only [e.symm_apply_apply] using h (e j)⟩
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact (small u).1 hu
  · intro hx
    change x ∈ sharpMod S.carrierModule at hx
    refine ⟨x ∘ e, (small (x ∘ e)).2 ?_, ?_⟩
    · simpa only [Function.comp_assoc, e.self_comp_symm, Function.comp_id] using hx
    · change (x ∘ e) ∘ e.symm = x
      rw [Function.comp_assoc, e.self_comp_symm, Function.comp_id]

omit [DecidableEq I] [DecidableEq J] in
theorem periodTrGram_unreindex {ι : Type} (e : J ≃ I)
    (P : Matrix I I E) (b : ι → J → E) :
    trGram (P.submatrix e e) b = trGram P (fun j => b j ∘ e.symm) := by
  apply Matrix.ext
  intro i j
  change tr (b i ⬝ᵥ P.submatrix e e *ᵥ b j) =
    tr ((b i ∘ e.symm) ⬝ᵥ P *ᵥ (b j ∘ e.symm))
  rw [← periodDot_reindex e, ← periodMatrixVector_reindex, Function.comp_assoc,
    e.symm_comp_self, Function.comp_id, Function.comp_assoc, e.symm_comp_self, Function.comp_id]


omit [DecidableEq I] [DecidableEq J] in
theorem periodInstOn_zero_unreindex {D : ℕ} {K : Type} [Field K] [NumberField K]
    {F : IntermediateField ℚ K} (e : J ≃ I) (p : ℕ)
    (P A : Matrix I I F) (b : Fin D → J → F) (eighth : Bool) :
    periodInstOn p b (P.submatrix e e) (A.submatrix e e) 0 eighth =
      periodInstOn p (fun j => b j ∘ e.symm) P A 0 eighth := by
  unfold periodInstOn
  rw [periodTrGram_unreindex, periodTrGram_unreindex]
  congr 1
  funext i
  simp only [trVal, zero_dotProduct]

theorem periodOfCoordsOn_unreindex {D : ℕ} (e : J ≃ I)
    (b : Fin D → J → E) (y : Fin D → ℤ) :
    ofCoordsOn b y ∘ e.symm = ofCoordsOn (fun j => b j ∘ e.symm) y := by
  have gram : trGram (1 : Matrix J J E) b = trGram 1 (fun j => b j ∘ e.symm) := by
    have eq : (1 : Matrix I I E).submatrix e e = 1 := Matrix.submatrix_one_equiv e
    exact eq ▸ periodTrGram_unreindex e 1 b
  funext q
  simp only [ofCoordsOn, gram, Function.comp_apply, Finset.sum_apply, Pi.smul_apply]

end PrimeFiltration.OneField
