import PrimeFiltration.RankOneArithmetic
import QL.Lattice.Hermitian.Degree.Covolume
import QL.Lattice.Hermitian.Module.Rank
import QL.NumberField.Place.Above

namespace PrimeFiltration.RankOne
open QL QL.P01 NumberField Matrix Module Finset

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin 2) ℚ F} {A : Fin 2 → Finset (ZMod p)}

private theorem zBasis (x : WrittenLattice 2 1) (U : HermitianLattice F (Fin 1))
    (enc : Presents θ x U) (rank : U.rank = 1) :
    ∃ b : Basis (Fin 2) ℤ U.carrierModule, ∀ j i, (b j).1 i = idealVector θ x 0 j := by
  classical
  let c : Fin 2 → U.carrierModule := fun j => ⟨fun _ => idealVector θ x 0 j,
    (enc.1 _).2 fun i => by fin_cases i; exact Submodule.subset_span ⟨j,rfl⟩⟩
  let push : F →ₗ[ℤ] (Fin 1 → F) := LinearMap.pi fun _ => LinearMap.id
  let f := U.carrierModule.subtype.restrictScalars ℤ
  have spans : ⊤ ≤ Submodule.span ℤ (Set.range c) := by
    intro y _
    have elem := (enc.1 y.1).1 y.2 0
    have he : push (y.1 0) ∈ (Submodule.span ℤ (Set.range (idealVector θ x 0))).map push := ⟨_,elem,rfl⟩
    rw [Submodule.map_span, ← Set.range_comp] at he
    have e : Set.range (push ∘ idealVector θ x 0) = f '' Set.range c := by rw [← Set.range_comp]; rfl
    rw [e, ← Submodule.map_span] at he
    obtain ⟨w, hw, eq⟩ := he
    have same : w = y := by apply Subtype.ext; funext i; fin_cases i; exact congrFun eq 0
    exact same ▸ hw
  have dim : Fintype.card (Fin 2) = Module.finrank ℤ U.carrierModule := by
    rw [finrank_int_eq_moduleRank_mul, show moduleRank U.carrierModule = 1 from rank,
      Module.finrank_eq_card_basis θ, one_mul]
  refine ⟨basisOfTopLeSpanOfCardEqFinrank c spans dim, ?_⟩
  intro j i
  rw [coe_basisOfTopLeSpanOfCardEqFinrank]

variable [IsTotallyReal F]

theorem covol_gram (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ F θ A)
    (x : WrittenLattice 2 1) (U : HermitianLattice F (Fin 1))
    (enc : Presents θ x U) (rank : U.rank = 1) :
    ((gram p (x.2 0 0) (idealRows x)).det : ℝ) = 4*(U.metric.covol U.carrierModule)^2 := by
  obtain ⟨b,hb⟩ := zBasis x U enc rank
  let G := gram p (x.2 0 0) (idealRows x)
  have degF : finrank ℚ F = 2 := by simp [Module.finrank_eq_card_basis θ]
  have inner (i j : Fin 2) : U.metric.inner (b i) (b j) = (G i j:ℝ)/2 := by
    rw [enc.2.inner_eq, tr, LinearMap.smul_apply, smul_eq_mul, degF]
    simp only [dotProduct, Fin.sum_univ_one, mulVec, Matrix.map_apply, hb]
    dsimp only [G]
    rw [gram_entry hz pres]
    push_cast
    rw [show idealVector θ x 0 i * (θ.equivFun.symm (x.2 0 0) * idealVector θ x 0 j) =
      θ.equivFun.symm (x.2 0 0) * θ.equivFun.symm (idealRows x i) * θ.equivFun.symm (idealRows x j) by
        change _ = _ * idealVector θ x 0 i * idealVector θ x 0 j; ring]
    norm_num; ring
  have eq := U.metric.covol_sq b
  rw [Matrix.det_fin_two] at eq
  simp only [Matrix.of_apply, inner] at eq
  change (G.det:ℝ) = _
  rw [Matrix.det_fin_two]; push_cast; linarith

theorem gram_pos (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ F θ A)
    (x : WrittenLattice 2 1) (U : HermitianLattice F (Fin 1))
    (enc : Presents θ x U) (rank : U.rank = 1) : (gram p (x.2 0 0) (idealRows x)).PosDef := by
  let G := gram p (x.2 0 0) (idealRows x)
  have posH (v : Place F) : 0 < v (θ.equivFun.symm (x.2 0 0)) := by
    have h := (U.metric.posDef v).diag_pos (i := 0)
    rwa [enc.2 v] at h
  have psd : G.PosSemidef := by
    apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    · ext i j
      simp only [conjTranspose_apply, star_trivial, G, gram_entry hz pres]
      congr 1; ring
    · intro u
      dsimp only [G]
      rw [star_trivial, gram_quad hz pres, ← Rat.cast_nonneg (K := ℝ), QL.trace_eq_sum]
      exact sum_nonneg fun v _ => by rw [map_mul, map_pow]; exact mul_nonneg (posH v).le (sq_nonneg _)
  apply psd.posDef_of_det_ne_zero
  intro e
  have det := covol_gram hz pres x U enc rank
  rw [e, Rat.cast_zero] at det
  have pos := U.metric.covol_pos U.finitelyGenerated
  nlinarith

theorem degree_scale (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ F θ A)
    (x : WrittenLattice 2 1) (U : HermitianLattice F (Fin 1))
    (enc : Presents θ x U) (rank : U.rank = 1) (q : ℚ) (hq : 0 < q)
    (short : q^2 ≤ 2 / (gram p (x.2 0 0) (idealRows x)).det) :
    Real.log ((p:ℝ)^2*q) ≤ 2*U.metric.degree U.carrierModule + 2*Real.log p + Real.log 2 := by
  let d := U.metric.degree U.carrierModule
  let vol := U.metric.covol U.carrierModule
  have dv : 0 < vol := U.metric.covol_pos U.finitelyGenerated
  have dim : finrank ℚ F = 2 := by simp [Module.finrank_eq_card_basis θ]
  have law : vol = intCovol F * Real.exp (-(2*d)) := by
    dsimp only [vol, d]
    rw [Metric.covol_eq _ U.finitelyGenerated, show moduleRank U.carrierModule = 1 from rank,
      dim, pow_one]; norm_num
  have lb : (1/2:ℝ) ≤ intCovol F := by
    rw [intCovol, dim]
    have absone : (1:ℝ) ≤ |(NumberField.discr F:ℝ)| := by
      exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero F)
    apply Real.le_sqrt_of_sq_le; norm_num; linarith
  have s : (q:ℝ)^2 ≤ 2 / (4*vol^2) := by
    have cast : (q:ℝ)^2 ≤ 2 / ((gram p (x.2 0 0) (idealRows x)).det:ℝ) := by exact_mod_cast short
    rwa [covol_gram hz pres x U enc rank] at cast
  have s' := (le_div_iff₀ (by positivity : 0 < 4*vol^2)).mp s
  have qpos : 0 < (q:ℝ) := by exact_mod_cast hq
  have uq : (q:ℝ)*vol ≤ 1 := by nlinarith [sq_nonneg ((q:ℝ)*vol - 1)]
  have u : (q:ℝ) ≤ 2*Real.exp (2*d) := by
    rw [law, Real.exp_neg] at uq
    have t : (q:ℝ)*intCovol F / Real.exp (2*d) ≤ 1 := by simpa [div_eq_mul_inv, mul_assoc] using uq
    have b := (div_le_iff₀ (Real.exp_pos _)).mp t
    nlinarith [mul_le_mul_of_nonneg_left lb qpos.le]
  have pp : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : Nat.Prime p).pos
  have logs := Real.log_le_log qpos u
  rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at logs
  rw [Real.log_mul (pow_pos pp 2).ne' qpos.ne', Real.log_pow]; change _ ≤ 2*d+2*Real.log p+Real.log 2; push_cast; linarith

end PrimeFiltration.RankOne
