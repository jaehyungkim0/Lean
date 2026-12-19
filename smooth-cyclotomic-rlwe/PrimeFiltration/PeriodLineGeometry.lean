import PrimeFiltration.PeriodLineSeed
import QL.Lattice.Hermitian.Degree.Covolume
import QL.Lattice.Hermitian.Module.Rank
import QL.NumberField.Place.Above

namespace PrimeFiltration.RankOne
open QL QL.P01 NumberField Matrix Module Finset

variable {p n : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ F} {A : Fin n → Finset (ZMod p)}

private theorem periodLineBasis (C : Matrix (Fin n) (Fin n) ℚ) (U : HermitianLattice F (Fin 1))
    (carrier : ∀ y, y ∈ U.carrierModule ↔ ∀ i,
      y i ∈ Submodule.span ℤ (Set.range fun j => θ.equivFun.symm (C j)))
    (rank : U.rank = 1) :
    ∃ b : Basis (Fin n) ℤ U.carrierModule, ∀ j i, (b j).1 i = θ.equivFun.symm (C j) := by
  classical
  let a (j : Fin n) := θ.equivFun.symm (C j)
  let c : Fin n → U.carrierModule := fun j => ⟨fun _ => a j,
    (carrier _).2 fun _ => Submodule.subset_span ⟨j,rfl⟩⟩
  let push : F →ₗ[ℤ] (Fin 1 → F) := LinearMap.pi fun _ => LinearMap.id
  let f := U.carrierModule.subtype.restrictScalars ℤ
  have spans : ⊤ ≤ Submodule.span ℤ (Set.range c) := by
    intro y _
    have elem := (carrier y.1).1 y.2 0
    have he : push (y.1 0) ∈ (Submodule.span ℤ (Set.range a)).map push := ⟨_,elem,rfl⟩
    rw [Submodule.map_span, ← Set.range_comp] at he
    have e : Set.range (push ∘ a) = f '' Set.range c := by rw [← Set.range_comp]; rfl
    rw [e, ← Submodule.map_span] at he
    obtain ⟨w, hw, eq⟩ := he
    have same : w = y := by apply Subtype.ext; funext i; fin_cases i; exact congrFun eq 0
    exact same ▸ hw
  have dim : Fintype.card (Fin n) = Module.finrank ℤ U.carrierModule := by
    rw [finrank_int_eq_moduleRank_mul, show moduleRank U.carrierModule = 1 from rank,
      Module.finrank_eq_card_basis θ, one_mul]
  refine ⟨basisOfTopLeSpanOfCardEqFinrank c spans dim, ?_⟩
  intro j i
  rw [coe_basisOfTopLeSpanOfCardEqFinrank]

variable [IsTotallyReal F]

/-- The ordinary trace Gram determinant is exactly the square of the
normalized Euclidean covolume times the dimension factor. -/
theorem periodLineGram_covol (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ F θ A)
    (size : ∀ i, (A i).card = finrank F K) (h : Fin n → ℚ) (C : Matrix (Fin n) (Fin n) ℚ)
    (U : HermitianLattice F (Fin 1))
    (carrier : ∀ y, y ∈ U.carrierModule ↔ ∀ i,
      y i ∈ Submodule.span ℤ (Set.range fun j => θ.equivFun.symm (C j)))
    (metric : U.metric.Over (formMatrix (θ.equivFun.symm h))) (rank : U.rank = 1) :
    let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
    ((periodLineGram T h C).det : ℝ) = (n : ℝ)^n * (U.metric.covol U.carrierModule)^2 := by
  obtain ⟨b,hb⟩ := periodLineBasis C U carrier rank
  let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
  let G := periodLineGram T h C
  have degree : finrank ℚ F = n := by simpa using Module.finrank_eq_card_basis θ
  have n0 : n ≠ 0 := degree ▸ Module.finrank_pos.ne'
  have inner (i j : Fin n) : U.metric.inner (b i) (b j) = (G i j:ℝ)/n := by
    rw [metric.inner_eq, tr, LinearMap.smul_apply, smul_eq_mul, degree]
    simp only [dotProduct, Fin.sum_univ_one, mulVec, formMatrix, hb]
    have entry : G i j = Algebra.trace ℚ F
        (θ.equivFun.symm h * θ.equivFun.symm (C i) * θ.equivFun.symm (C j)) :=
      periodLineGram_eq hz pres size h C i j
    rw [entry, show θ.equivFun.symm (C i) * (θ.equivFun.symm h * θ.equivFun.symm (C j)) =
      θ.equivFun.symm h * θ.equivFun.symm (C i) * θ.equivFun.symm (C j) by ring]
    push_cast
    ring
  have matrixEq : (Matrix.of fun i j => U.metric.inner (b i) (b j)) =
      (n : ℝ)⁻¹ • G.map (Rat.castHom ℝ) := by
    apply Matrix.ext
    intro i j
    rw [Matrix.of_apply, inner, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, div_eq_inv_mul]
    rfl
  have detMap : (G.map (Rat.castHom ℝ)).det = (G.det : ℝ) :=
    ((Rat.castHom ℝ).map_det G).symm
  have square := U.metric.covol_sq b
  rw [matrixEq, det_smul, Fintype.card_fin, detMap, inv_pow] at square
  change (G.det : ℝ) = _
  rw [square]
  field_simp

theorem periodLineGram_pos (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ F θ A)
    (size : ∀ i, (A i).card = finrank F K) (h : Fin n → ℚ) (C : Matrix (Fin n) (Fin n) ℚ)
    (U : HermitianLattice F (Fin 1))
    (carrier : ∀ y, y ∈ U.carrierModule ↔ ∀ i,
      y i ∈ Submodule.span ℤ (Set.range fun j => θ.equivFun.symm (C j)))
    (metric : U.metric.Over (formMatrix (θ.equivFun.symm h))) (rank : U.rank = 1) :
    let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
    (periodLineGram T h C).PosDef := by
  let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
  let G := periodLineGram T h C
  have posH (v : Place F) : 0 < v (θ.equivFun.symm h) := by
    have e := (U.metric.posDef v).diag_pos (i := 0)
    rwa [metric v] at e
  have psd : G.PosSemidef := by
    apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    · apply Matrix.ext
      intro i j
      change star (G j i) = G i j
      rw [star_trivial, (show G j i = _ from periodLineGram_eq hz pres size h C j i),
        (show G i j = _ from periodLineGram_eq hz pres size h C i j)]
      congr 1
      ring
    · intro u
      rw [star_trivial, (show _ = _ from periodLineGram_quad hz pres size h C u), ← Rat.cast_nonneg (K := ℝ),
        QL.trace_eq_sum]
      exact sum_nonneg fun v _ => by rw [map_mul, map_pow]; exact mul_nonneg (posH v).le (sq_nonneg _)
  apply psd.posDef_of_det_ne_zero
  intro e
  have degree : finrank ℚ F = n := by simpa using Module.finrank_eq_card_basis θ
  have npos : 0 < n := degree ▸ Module.finrank_pos
  have vol := U.metric.covol_pos U.finitelyGenerated
  have det := periodLineGram_covol hz pres size h C U carrier metric rank
  change (G.det : ℝ) = _ at det
  rw [e, Rat.cast_zero] at det
  have : (0 : ℝ) < (n : ℝ)^n * (U.metric.covol U.carrierModule)^2 := by positivity
  exact this.ne' det.symm

end PrimeFiltration.RankOne
