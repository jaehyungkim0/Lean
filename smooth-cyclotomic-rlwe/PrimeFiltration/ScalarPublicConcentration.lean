import PrimeFiltration.PrimePublicLattice
import PrimeFiltration.SmoothTotientDiscriminant
import PrimeFiltration.CertifiedRecovery
import PrimeFiltration.RecoveryCertificate
import PrimeFiltration.RecoveryCongruences
import QL.Lattice.Gauss.Mass.Basic
import QL.Lattice.Gauss.Mass.Coset
import QL.NumberField.Dedekind.Divisors
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Complex.ExponentialBounds

namespace PrimeFiltration

open NumberField Module Matrix Ideal QL QL.Euclid MeasureTheory ProbabilityTheory Real Finset
open scoped InnerProductSpace ENNReal Pointwise

/-! ### Section 1: Unit-covolume archimedean embedding for an arbitrary number field -/

section UnitCovolumeEmbedding

variable (F : Type) [Field F] [NumberField F]

/-- The archimedean space of all complex embeddings of `F`. -/
abbrev ScalarArchSpace := EuclideanSpace ℂ (Place F ℂ)

/-- The product archimedean space for `r` coordinates over `F`. -/
abbrev ScalarProdSpace (r : ℕ) := PiLp 2 (fun _ : Fin r => ScalarArchSpace F)

/-- The root discriminant `Δ = |disc F|^(1/n)` of `F`. -/
noncomputable def scalarRootDiscr : ℝ :=
  |(NumberField.discr F : ℝ)| ^ ((finrank ℚ F : ℝ)⁻¹)

/-- The scaling factor `Δ^(-1/2)` that makes `𝓞 F` have unit covolume. -/
noncomputable def scalarArchScale : ℝ :=
  Real.sqrt (scalarRootDiscr F)⁻¹

variable {F}

theorem scalarRootDiscr_pos : 0 < scalarRootDiscr F :=
  Real.rpow_pos_of_pos (abs_pos.2 (Int.cast_ne_zero.2 (NumberField.discr_ne_zero F))) _

theorem scalarRootDiscr_pow : scalarRootDiscr F ^ finrank ℚ F = |(NumberField.discr F : ℝ)| :=
  Real.rpow_inv_natCast_pow (abs_nonneg _) (Module.finrank_pos (R := ℚ) (M := F)).ne'

theorem scalarArchScale_pos : 0 < scalarArchScale F :=
  Real.sqrt_pos.2 (inv_pos.2 scalarRootDiscr_pos)

theorem scalarArchScale_sq : scalarArchScale F ^ 2 = (scalarRootDiscr F)⁻¹ :=
  Real.sq_sqrt (inv_nonneg.2 scalarRootDiscr_pos.le)

theorem sqrt_degree_div_rootDiscr_pow :
    Real.sqrt ((finrank ℚ F : ℝ) / scalarRootDiscr F) ^ finrank ℚ F = (intCovol F)⁻¹ := by
  have hn : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 Module.finrank_pos
  have hΔ : 0 < scalarRootDiscr F := scalarRootDiscr_pos
  refine (pow_left_inj₀ (by positivity) (inv_pos.2 intCovol_pos).le two_ne_zero).1 ?_
  rw [← pow_mul, mul_comm (finrank ℚ F) 2, pow_mul, Real.sq_sqrt (by positivity),
    div_pow, scalarRootDiscr_pow, inv_pow, intCovol, Real.sq_sqrt (by positivity), inv_div]

variable (F)

/-- The unit-covolume archimedean embedding `ι_F : F →ₗ[ℚ] ScalarArchSpace F`. -/
noncomputable def scalarArchEmb : F →ₗ[ℚ] ScalarArchSpace F where
  toFun x := WithLp.toLp 2 fun v => (scalarArchScale F : ℂ) * v x
  map_add' x y := by
    ext v
    change (scalarArchScale F : ℂ) * v (x + y) = _ + _
    simp [mul_add]
  map_smul' q x := by
    ext v
    change (scalarArchScale F : ℂ) * v (q • x) = q • ((scalarArchScale F : ℂ) * v x)
    rw [Algebra.smul_def, map_mul, eq_ratCast, map_ratCast, Rat.smul_def]
    ring

/-- The coordinatewise unit-covolume embedding `ι_{F^r} : (Fin r → F) →ₗ[ℚ] ScalarProdSpace F r`. -/
noncomputable def scalarProdEmb (r : ℕ) : (Fin r → F) →ₗ[ℚ] ScalarProdSpace F r where
  toFun z := WithLp.toLp 2 fun i => scalarArchEmb F (z i)
  map_add' z₁ z₂ := by
    apply (WithLp.linearEquiv 2 ℝ _).injective
    funext i
    exact map_add (scalarArchEmb F) (z₁ i) (z₂ i)
  map_smul' q z := by
    apply (WithLp.linearEquiv 2 ℝ _).injective
    funext i
    change scalarArchEmb F (q • z i) = q • scalarArchEmb F (z i)
    exact map_smul (scalarArchEmb F) q (z i)

variable {F}

@[simp] theorem scalarArchEmb_apply (x : F) (v : Place F ℂ) :
    (scalarArchEmb F x).ofLp v = (scalarArchScale F : ℂ) * v x := rfl

@[simp] theorem scalarProdEmb_apply {r : ℕ} (z : Fin r → F) (i : Fin r) :
    (scalarProdEmb F r z).ofLp i = scalarArchEmb F (z i) := rfl

theorem scalarArchEmb_norm_sq (x : F) :
    ‖scalarArchEmb F x‖ ^ 2 = (∑ v : Place F ℂ, ‖v x‖ ^ 2) / scalarRootDiscr F := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [scalarArchEmb_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg scalarArchScale_pos.le,
    mul_pow, scalarArchScale_sq, inv_mul_eq_div]
  rw [Finset.sum_div]

theorem scalarProdEmb_norm_sq {r : ℕ} (z : Fin r → F) :
    ‖scalarProdEmb F r z‖ ^ 2 =
      (∑ i : Fin r, ∑ v : Place F ℂ, ‖v (z i)‖ ^ 2) / scalarRootDiscr F := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [scalarProdEmb_apply, scalarArchEmb_norm_sq, ← Finset.sum_div]

/-- The uniform weight-1 metric on `Fin r → F`. -/
def scalarUnitMetric (r : ℕ) : Metric F (Fin r) ℂ :=
  recoveryWeightMetric (fun _ => (1 : ℚ)) (fun _ => by norm_num)

theorem scalarUnitMetric_inner_self {r : ℕ} (z : Fin r → F) :
    (scalarUnitMetric (F := F) r).inner z z =
      (∑ i : Fin r, ∑ v : Place F ℂ, ‖v (z i)‖ ^ 2) / (finrank ℚ F : ℝ) := by
  rw [Metric.inner_self, mean]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  change (Metric.form (scalarUnitMetric (F := F) r) v (atPlace v z) (atPlace v z)).re = _
  rw [Metric.form_eq]
  simp only [scalarUnitMetric, recoveryWeightMetric, Matrix.mulVec_diagonal, dotProduct,
    QL.atPlace, Rat.cast_one, one_mul, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change ((starRingEnd ℂ) (v (z i)) * v (z i)).re = ‖v (z i)‖ ^ 2
  rw [mul_comm, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]

theorem scalarProdEmb_norm_eq {r : ℕ} (z : Fin r → F) :
    ‖scalarProdEmb F r z‖ =
      Real.sqrt ((finrank ℚ F : ℝ) / scalarRootDiscr F) * (scalarUnitMetric (F := F) r).norm z := by
  have hn : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 Module.finrank_pos
  have hΔ : 0 < scalarRootDiscr F := scalarRootDiscr_pos
  have hinner : 0 ≤ (scalarUnitMetric (F := F) r).inner z z := by
    rw [scalarUnitMetric_inner_self]
    positivity
  refine (pow_left_inj₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) two_ne_zero).1 ?_
  rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hinner,
    scalarProdEmb_norm_sq, scalarUnitMetric_inner_self]
  field_simp [hn.ne', hΔ.ne']

theorem scalarProdEmb_scaled_realizes (r : ℕ) :
    (scalarUnitMetric (F := F) r).Realizes
      ((Real.sqrt ((finrank ℚ F : ℝ) / scalarRootDiscr F))⁻¹ •
        (scalarProdEmb F r).toAddMonoidHom) := by
  intro z
  change ‖(Real.sqrt ((finrank ℚ F : ℝ) / scalarRootDiscr F))⁻¹ • scalarProdEmb F r z‖ = _
  have hc : 0 < Real.sqrt ((finrank ℚ F : ℝ) / scalarRootDiscr F) :=
    Real.sqrt_pos.2 (div_pos (Nat.cast_pos.2 Module.finrank_pos) scalarRootDiscr_pos)
  rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 hc).le, scalarProdEmb_norm_eq,
    inv_mul_cancel_left₀ hc.ne']

theorem scalarProdEmb_injective (r : ℕ) : Function.Injective (scalarProdEmb F r) := by
  have hc : (Real.sqrt ((finrank ℚ F : ℝ) / scalarRootDiscr F))⁻¹ ≠ 0 :=
    inv_ne_zero (Real.sqrt_pos.2 (div_pos (Nat.cast_pos.2 Module.finrank_pos) scalarRootDiscr_pos)).ne'
  intro x y hxy
  apply (scalarProdEmb_scaled_realizes (F := F) r).injective
  change (Real.sqrt ((finrank ℚ F : ℝ) / scalarRootDiscr F))⁻¹ • scalarProdEmb F r x =
    (Real.sqrt ((finrank ℚ F : ℝ) / scalarRootDiscr F))⁻¹ • scalarProdEmb F r y
  rw [hxy]

theorem scalarArchEmb_injective : Function.Injective (scalarArchEmb F) := by
  intro x y hxy
  have h := @scalarProdEmb_injective F _ _ 1 (fun _ => x) (fun _ => y) (by
    apply (WithLp.linearEquiv 2 ℝ _).injective
    funext i
    exact hxy)
  exact congrFun h 0

theorem scalarProdEmb_imageZ_eq_smul {r : ℕ} (Y : Submodule (𝓞 F) (Fin r → F)) :
    imageZ (scalarProdEmb F r).toAddMonoidHom Y =
      Real.sqrt ((finrank ℚ F : ℝ) / scalarRootDiscr F) •
        imageZ ((Real.sqrt ((finrank ℚ F : ℝ) / scalarRootDiscr F))⁻¹ •
          (scalarProdEmb F r).toAddMonoidHom) Y := by
  have hc : 0 < Real.sqrt ((finrank ℚ F : ℝ) / scalarRootDiscr F) :=
    Real.sqrt_pos.2 (div_pos (Nat.cast_pos.2 Module.finrank_pos) scalarRootDiscr_pos)
  ext v
  simp only [mem_imageZ, Euclid.mem_smul]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, ⟨x, hx, rfl⟩, smul_inv_smul₀ hc.ne' _⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, (smul_inv_smul₀ hc.ne' _).symm⟩

theorem scalarProdEmb_isDiscrete {r : ℕ} {Y : Submodule (𝓞 F) (Fin r → F)} (hY : Y.FG) :
    IsDiscreteLattice (imageZ (scalarProdEmb F r).toAddMonoidHom Y) := by
  rw [scalarProdEmb_imageZ_eq_smul]
  have : IsDiscreteLattice (imageZ ((Real.sqrt ((finrank ℚ F : ℝ) / scalarRootDiscr F))⁻¹ •
      (scalarProdEmb F r).toAddMonoidHom) Y) :=
    (scalarProdEmb_scaled_realizes (F := F) r).isLat hY
  exact IsDiscreteLattice.smul _

theorem scalarProdEmb_rank {r : ℕ} {Y : Submodule (𝓞 F) (Fin r → F)} (hY : Y.FG) :
    latticeRank (imageZ (scalarProdEmb F r).toAddMonoidHom Y) = moduleRank Y * finrank ℚ F := by
  have hc : (Real.sqrt ((finrank ℚ F : ℝ) / scalarRootDiscr F)) ≠ 0 :=
    (Real.sqrt_pos.2 (div_pos (Nat.cast_pos.2 Module.finrank_pos) scalarRootDiscr_pos)).ne'
  rw [scalarProdEmb_imageZ_eq_smul]
  have : IsDiscreteLattice (imageZ ((Real.sqrt ((finrank ℚ F : ℝ) / scalarRootDiscr F))⁻¹ •
      (scalarProdEmb F r).toAddMonoidHom) Y) :=
    (scalarProdEmb_scaled_realizes (F := F) r).isLat hY
  rw [IsDiscreteLattice.rk_smul hc]
  exact (scalarProdEmb_scaled_realizes (F := F) r).rk_imageZ

theorem scalarProdEmb_covol {r : ℕ} {Y : Submodule (𝓞 F) (Fin r → F)} (hY : Y.FG) :
    covolume (imageZ (scalarProdEmb F r).toAddMonoidHom Y) =
      Real.exp (-(finrank ℚ F * (scalarUnitMetric (F := F) r).degree Y)) := by
  have hc : 0 < Real.sqrt ((finrank ℚ F : ℝ) / scalarRootDiscr F) :=
    Real.sqrt_pos.2 (div_pos (Nat.cast_pos.2 Module.finrank_pos) scalarRootDiscr_pos)
  rw [scalarProdEmb_imageZ_eq_smul]
  have hlat : IsDiscreteLattice (imageZ ((Real.sqrt ((finrank ℚ F : ℝ) / scalarRootDiscr F))⁻¹ •
      (scalarProdEmb F r).toAddMonoidHom) Y) :=
    (scalarProdEmb_scaled_realizes (F := F) r).isLat hY
  rw [hlat.covol_smul hc, (scalarProdEmb_scaled_realizes (F := F) r).rk_imageZ,
    (scalarProdEmb_scaled_realizes (F := F) r).covol_imageZ hY,
    (scalarUnitMetric (F := F) r).covol_eq hY,
    mul_comm (moduleRank Y) (finrank ℚ F), pow_mul, sqrt_degree_div_rootDiscr_pow,
    inv_pow, ← mul_assoc, inv_mul_cancel₀ (pow_pos intCovol_pos _).ne', one_mul]

/-- The unit-covolume embedding restricted to `𝓞 F` as a `ℤ`-linear map. -/
noncomputable def scalarArchEmbInt (F : Type) [Field F] [NumberField F] :
    (𝓞 F) →ₗ[ℤ] ScalarArchSpace F :=
  ((scalarArchEmb F).restrictScalars ℤ).comp ((Algebra.linearMap (𝓞 F) F).restrictScalars ℤ)

/-- The unit-covolume Euclidean lattice of an integral ideal `I : Ideal (𝓞 F)`. -/
noncomputable def scalarIdealLattice (I : Ideal (𝓞 F)) : Submodule ℤ (ScalarArchSpace F) :=
  (I.restrictScalars ℤ).map (scalarArchEmbInt F)

/-- The canonical linear isometry equivalence between `ScalarArchSpace F` and `ScalarProdSpace F 1`. -/
noncomputable def scalarArchToProd1 : ScalarArchSpace F ≃ₗᵢ[ℝ] ScalarProdSpace F 1 where
  toFun x := WithLp.toLp 2 fun _ => x
  invFun y := y.ofLp 0
  left_inv _ := rfl
  right_inv y := by
    apply (WithLp.linearEquiv 2 ℝ _).injective
    funext i
    fin_cases i
    rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' x := by
    refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
    rw [PiLp.norm_sq_eq_of_L2]
    change ∑ _ : Fin 1, ‖x‖ ^ 2 = ‖x‖ ^ 2
    simp

private noncomputable def scalarIdealToFin1 (I : Ideal (𝓞 F)) : Submodule (𝓞 F) (Fin 1 → F) :=
  Submodule.map ((LinearEquiv.funUnique (Fin 1) (𝓞 F) F).symm.toLinearMap.comp (Algebra.linearMap (𝓞 F) F)) I

private theorem scalarIdealToFin1_fg (I : Ideal (𝓞 F)) : (scalarIdealToFin1 I).FG :=
  (IsNoetherian.noetherian I).map _

private theorem scalarIdealLattice_image_prod1 (I : Ideal (𝓞 F)) :
    linearImage (scalarArchToProd1 (F := F)).toLinearIsometry.toLinearMap (scalarIdealLattice I) =
      imageZ (scalarProdEmb F 1).toAddMonoidHom (scalarIdealToFin1 I) := by
  ext v
  simp only [linearImage, Submodule.mem_map, scalarIdealLattice, mem_imageZ, scalarIdealToFin1]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨fun _ => (x : F), ⟨x, hx, rfl⟩, ?_⟩
    rfl
  · rintro ⟨z, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨scalarArchEmb F (x : F), ⟨x, hx, rfl⟩, ?_⟩
    rfl

theorem scalarIdealLattice_isDiscrete (I : Ideal (𝓞 F)) :
    IsDiscreteLattice (scalarIdealLattice I) := by
  have hlat := scalarProdEmb_isDiscrete (F := F) (r := 1) (scalarIdealToFin1_fg I)
  rw [← scalarIdealLattice_image_prod1 I] at hlat
  have hback : linearImage (scalarArchToProd1 (F := F)).symm.toLinearMap
      (linearImage (scalarArchToProd1 (F := F)).toLinearIsometry.toLinearMap (scalarIdealLattice I)) =
      scalarIdealLattice I := by
    ext v
    simp only [linearImage, Submodule.mem_map]
    constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      simpa using hw
    · intro hv
      exact ⟨scalarArchToProd1 v, ⟨v, hv, rfl⟩, by simp⟩
  rw [← hback]
  exact hlat.isLat_linearImage_of_injective (scalarArchToProd1 (F := F)).symm.injective

omit [NumberField F] in
private theorem scalarIdealToFin1_top_pseudoBasis :
    IsPseudoBasis (scalarIdealToFin1 (⊤ : Ideal (𝓞 F)))
      (fun _ : Fin 1 => (1 : FractionalIdealOf F)) (fun _ => fun _ => (1 : F)) := by
  refine ⟨fun _ => one_ne_zero, ?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro g hg i
    fin_cases i
    have h0 := congrFun hg 0
    simpa using h0
  · ext z
    simp only [scalarIdealToFin1, Submodule.mem_map, Submodule.mem_top, true_and,
      LinearMap.comp_apply, LinearEquiv.coe_coe, iSup_unique, mem_idealLine]
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨(x : F), (FractionalIdeal.mem_one_iff (nonZeroDivisors (𝓞 F))).2 ⟨x, rfl⟩, ?_⟩
      ext i; simp
    · rintro ⟨c, hc, rfl⟩
      obtain ⟨x, rfl⟩ := (FractionalIdeal.mem_one_iff (nonZeroDivisors (𝓞 F))).1 hc
      exact ⟨x, by ext i; simp⟩

theorem scalarIdealLattice_rank {I : Ideal (𝓞 F)} (hI : I ≠ ⊥) :
    latticeRank (scalarIdealLattice I) = finrank ℚ F := by
  have htop := scalarIdealLattice_isDiscrete (⊤ : Ideal (𝓞 F))
  have htop_rk : latticeRank (scalarIdealLattice (⊤ : Ideal (𝓞 F))) = finrank ℚ F := by
    have hiso := htop.isometric_map (scalarArchToProd1 (F := F)).toLinearIsometry
    rw [← hiso.rk_eq, scalarIdealLattice_image_prod1 ⊤,
      scalarProdEmb_rank (scalarIdealToFin1_fg ⊤),
      scalarIdealToFin1_top_pseudoBasis.rk_eq, Fintype.card_fin, one_mul]
  have hle : scalarIdealLattice I ≤ scalarIdealLattice (⊤ : Ideal (𝓞 F)) :=
    Submodule.map_mono (fun _ _ => trivial)
  have hinj : Function.Injective (scalarArchEmbInt F) :=
    scalarArchEmb_injective.comp (IsFractionRing.injective (𝓞 F) F)
  have hrel : (scalarIdealLattice I).toAddSubgroup.relIndex
      (scalarIdealLattice (⊤ : Ideal (𝓞 F))).toAddSubgroup = Ideal.absNorm I := by
    change (AddSubgroup.map (scalarArchEmbInt F).toAddMonoidHom (I.restrictScalars ℤ).toAddSubgroup).relIndex
      (AddSubgroup.map (scalarArchEmbInt F).toAddMonoidHom ((⊤ : Ideal (𝓞 F)).restrictScalars ℤ).toAddSubgroup) = _
    rw [AddSubgroup.relIndex_map_map_of_injective _ _ hinj]
    change I.toAddSubgroup.relIndex ⊤ = _
    rw [AddSubgroup.relIndex_top_right]
    rfl
  have hne : (scalarIdealLattice I).toAddSubgroup.relIndex
      (scalarIdealLattice (⊤ : Ideal (𝓞 F))).toAddSubgroup ≠ 0 := by
    rw [hrel]
    exact Ideal.absNorm_eq_zero_iff.not.2 hI
  exact (htop.rk_eq_of_relIndex hle hne).trans htop_rk

theorem scalarIdealLattice_covol {I : Ideal (𝓞 F)} (hI : I ≠ ⊥) :
    covolume (scalarIdealLattice I) = Ideal.absNorm I := by
  have htop := scalarIdealLattice_isDiscrete (⊤ : Ideal (𝓞 F))
  have hcovol_top : covolume (scalarIdealLattice (⊤ : Ideal (𝓞 F))) = 1 := by
    have hiso := htop.isometric_map (scalarArchToProd1 (F := F)).toLinearIsometry
    rw [← hiso.covol_eq, scalarIdealLattice_image_prod1 ⊤]
    have hY := scalarIdealToFin1_fg (F := F) ⊤
    have hcov := scalarProdEmb_covol hY
    have hpb := scalarIdealToFin1_top_pseudoBasis (F := F)
    have hsq := hpb.covol_sq (scalarUnitMetric (F := F) 1)
    have hgd : ∀ v : Place F ℂ, (scalarUnitMetric (F := F) 1).gramDeterminant v (fun _ : Fin 1 => fun _ : Fin 1 => (1 : F)) = 1 := by
      intro v
      simp [Metric.gramDeterminant, scalarUnitMetric, recoveryWeightMetric, dotProduct]
    simp only [hgd, Finset.prod_const_one, mul_one, FractionalIdeal.absNorm_one, Rat.cast_one,
      one_mul, Fin.prod_univ_one] at hsq
    have hcov_eq : (scalarUnitMetric (F := F) 1).covol (scalarIdealToFin1 ⊤) = intCovol F :=
      (pow_left_inj₀ ((scalarUnitMetric (F := F) 1).covol_pos hY).le intCovol_pos.le two_ne_zero).1 hsq
    have hdeg : (scalarUnitMetric (F := F) 1).degree (scalarIdealToFin1 ⊤) = 0 := by
      rw [(scalarUnitMetric (F := F) 1).deg_eq_covol hY, hpb.rk_eq, Fintype.card_fin, Nat.cast_one,
        one_mul, hcov_eq, sub_self, zero_div]
    rw [hcov, hdeg, mul_zero, neg_zero, Real.exp_zero]
  have hle : scalarIdealLattice I ≤ scalarIdealLattice (⊤ : Ideal (𝓞 F)) :=
    Submodule.map_mono (fun _ _ => trivial)
  have hrk : latticeRank (scalarIdealLattice I) = latticeRank (scalarIdealLattice (⊤ : Ideal (𝓞 F))) := by
    rw [scalarIdealLattice_rank hI, scalarIdealLattice_rank top_ne_bot]
  rw [htop.covol_eq_relIndex_mul hle hrk, hcovol_top, mul_one]
  have hinj : Function.Injective (scalarArchEmbInt F) :=
    scalarArchEmb_injective.comp (IsFractionRing.injective (𝓞 F) F)
  have hrel : (scalarIdealLattice I).toAddSubgroup.relIndex
      (scalarIdealLattice (⊤ : Ideal (𝓞 F))).toAddSubgroup = Ideal.absNorm I := by
    change (AddSubgroup.map (scalarArchEmbInt F).toAddMonoidHom (I.restrictScalars ℤ).toAddSubgroup).relIndex
      (AddSubgroup.map (scalarArchEmbInt F).toAddMonoidHom ((⊤ : Ideal (𝓞 F)).restrictScalars ℤ).toAddSubgroup) = _
    rw [AddSubgroup.relIndex_map_map_of_injective _ _ hinj]
    change I.toAddSubgroup.relIndex ⊤ = _
    rw [AddSubgroup.relIndex_top_right]
    rfl
  rw [hrel]

end UnitCovolumeEmbedding

/-! ### Section 2: Shortest vector bounds for `ι_F(I)` and its dual `(ι_F I)*` -/

section ShortestVectors

variable {F : Type} [Field F] [NumberField F]

/-- Inner product of `ι_F x` and `ι_F y` via complex conjugation `conj` on `F`. -/
theorem scalarArchEmb_inner_eq_trace
    (conj : F →+* F) (hconj : ∀ (v : Place F ℂ) x, v (conj x) = star (v x)) (x y : F) :
    ⟪scalarArchEmb F x, scalarArchEmb F y⟫_ℝ =
      (Algebra.trace ℚ F (x * conj y) : ℝ) / scalarRootDiscr F := by
  rw [real_inner_comm, PiLp.inner_apply]
  have entry (v : Place F ℂ) :
      ⟪(scalarArchEmb F y).ofLp v, (scalarArchEmb F x).ofLp v⟫_ℝ =
        (scalarRootDiscr F)⁻¹ * (v (x * conj y)).re := by
    simp only [scalarArchEmb_apply, Complex.inner, map_mul, Complex.conj_ofReal, hconj]
    rw [show (scalarArchScale F : ℂ) * v x * ((scalarArchScale F : ℂ) * (starRingEnd ℂ) (v y)) =
        ((scalarArchScale F ^ 2 : ℝ) : ℂ) * (v x * star (v y)) by rw [RCLike.star_def]; push_cast; ring,
      Complex.re_ofReal_mul, scalarArchScale_sq]
  simp_rw [entry]
  rw [← Finset.mul_sum, ← Complex.re_sum, ← trace_eq_sum (𝕜 := ℂ), Complex.ratCast_re,
    inv_mul_eq_div]

/-- Shortest nonzero vector in `ι_F(I)` has squared norm at least `n * Nm(I)^(2/n) / Δ`. -/
theorem scalarIdealLattice_minNorm_sq {I : Ideal (𝓞 F)} (_hI : I ≠ ⊥)
    {v : ScalarArchSpace F} (hv : v ∈ scalarIdealLattice I) (hv0 : v ≠ 0) :
    (finrank ℚ F : ℝ) * ((Ideal.absNorm I : ℝ) ^ ((finrank ℚ F : ℝ)⁻¹)) ^ 2 / scalarRootDiscr F ≤
      ‖v‖ ^ 2 := by
  obtain ⟨x, hx, rfl⟩ := hv
  have hx0 : x ≠ 0 := by
    intro h0
    apply hv0
    simp [h0]
  have hn : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 Module.finrank_pos
  have hΔ : 0 < scalarRootDiscr F := scalarRootDiscr_pos
  change _ ≤ ‖scalarArchEmb F (x : F)‖ ^ 2
  rw [scalarArchEmb_norm_sq]
  apply div_le_div_of_nonneg_right _ hΔ.le
  -- AM-GM on `{‖σ x‖^2 | σ : Place F ℂ}`
  have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ
    (fun _ : Place F ℂ => (finrank ℚ F : ℝ)⁻¹)
    (fun σ : Place F ℂ => ‖σ (x : F)‖ ^ 2)
    (fun _ _ => inv_nonneg.2 hn.le)
    (by rw [Finset.sum_const, Finset.card_univ, card_place, nsmul_eq_mul, mul_inv_cancel₀ hn.ne'])
    (fun _ _ => sq_nonneg _)
  rw [← Finset.mul_sum, Real.finsetProd_rpow Finset.univ (fun σ : Place F ℂ => ‖σ (x : F)‖ ^ 2)
    (fun _ _ => sq_nonneg _), Finset.prod_pow] at hamgm
  -- Product of `‖σ x‖` is `|Norm_{F/ℚ}(x)| = absNorm (span {x}) ≥ absNorm I`
  have hprod : ∏ σ : Place F ℂ, ‖σ (x : F)‖ = (Ideal.absNorm (Ideal.span {x}) : ℝ) := by
    have hprod_eq : (∏ σ : Place F ℂ, σ (x : F)) = ∏ σ : F →ₐ[ℚ] ℂ, σ (x : F) :=
      Fintype.prod_equiv (RingHom.equivRatAlgHom F ℂ) _ _ (fun _ => rfl)
    rw [← norm_prod, hprod_eq, ← Algebra.norm_eq_prod_embeddings ℚ ℂ (x : F)]
    have hnorm : Algebra.norm ℚ (x : F) = (Algebra.norm ℤ x : ℚ) :=
      (Algebra.coe_norm_int x).symm
    rw [hnorm, eq_ratCast, Complex.norm_ratCast, Rat.cast_intCast, ← Int.cast_abs, ← Int.natCast_natAbs,
      Int.cast_natCast, Ideal.absNorm_span_singleton]
  have hdvd : Ideal.absNorm I ≤ Ideal.absNorm (Ideal.span {x}) := by
    have hsp : Ideal.span {x} ≠ ⊥ := mt Ideal.span_singleton_eq_bot.1 hx0
    have hpos : 0 < Ideal.absNorm (Ideal.span {x}) :=
      Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 hsp)
    exact Nat.le_of_dvd hpos (map_dvd Ideal.absNorm (Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem I).2 hx)))
  have hnorm_le : ((Ideal.absNorm I : ℝ) ^ ((finrank ℚ F : ℝ)⁻¹)) ^ 2 ≤
      ((∏ σ : Place F ℂ, ‖σ (x : F)‖) ^ 2) ^ ((finrank ℚ F : ℝ)⁻¹) := by
    rw [hprod, ← Real.rpow_natCast ((Ideal.absNorm (Ideal.span {x}) : ℝ)) 2,
      ← Real.rpow_mul (Nat.cast_nonneg _), mul_comm ((2 : ℕ) : ℝ),
      Real.rpow_mul (Nat.cast_nonneg _), Real.rpow_natCast]
    exact pow_le_pow_left₀ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.2 hdvd) (inv_nonneg.2 hn.le)) 2
  have hle := hnorm_le.trans hamgm
  rwa [inv_mul_eq_div, le_div_iff₀ hn, mul_comm] at hle

/-- Coordinatewise complex conjugation on `ScalarArchSpace F` as an `ℝ`-linear isometry. -/
noncomputable def scalarArchConj : ScalarArchSpace F →ₗᵢ[ℝ] ScalarArchSpace F where
  toFun v := WithLp.toLp 2 fun σ => star (v.ofLp σ)
  map_add' u v := by ext σ; simp
  map_smul' r v := by
    ext σ
    change star ((r : ℂ) * v.ofLp σ) = (r : ℂ) * star (v.ofLp σ)
    simp
  norm_map' v := by
    refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp

/-- Shortest nonzero vector in `dual (ι_F I)` has squared norm at least `n / (Nm(I)^(2/n) * Δ)`. -/
theorem scalarIdealLattice_dual_minNorm_sq
    (conj : F →+* F) (hconj : ∀ (v : Place F ℂ) x, v (conj x) = star (v x))
    {I : Ideal (𝓞 F)} (hI : I ≠ ⊥)
    {y : ScalarArchSpace F} (hy : y ∈ dual (scalarIdealLattice I)) (hy0 : y ≠ 0) :
    (finrank ℚ F : ℝ) / (((Ideal.absNorm I : ℝ) ^ ((finrank ℚ F : ℝ)⁻¹)) ^ 2 * scalarRootDiscr F) ≤
      ‖y‖ ^ 2 := by
  classical
  have hn : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 Module.finrank_pos
  have hΔ : 0 < scalarRootDiscr F := scalarRootDiscr_pos
  have hI_norm_pos : (0 : ℝ) < Ideal.absNorm I :=
    Nat.cast_pos.2 (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 hI))
  have hlat := scalarIdealLattice_isDiscrete I
  have hrk := scalarIdealLattice_rank hI
  -- Helper: `conj` is an involution
  have hconj_inv : ∀ x : F, conj (conj x) = x := by
    intro x
    let v : Place F ℂ := Classical.arbitrary (Place F ℂ)
    apply v.injective
    rw [hconj, hconj, star_star]
  -- Helper: `scalarArchConj (scalarArchEmb F x) = scalarArchEmb F (conj x)`
  have hconj_emb : ∀ x : F, scalarArchConj (scalarArchEmb F x) = scalarArchEmb F (conj x) := by
    intro x
    ext σ
    change star ((scalarArchScale F : ℂ) * σ x) = (scalarArchScale F : ℂ) * σ (conj x)
    rw [star_mul', RCLike.star_def, Complex.conj_ofReal, hconj]
    rfl
  -- Pick a ℤ-basis of `scalarIdealLattice I` coming from elements `b_i ∈ I`
  let e : Basis (Fin (finrank ℚ F)) ℤ (scalarIdealLattice I) :=
    (finBasis ℤ (scalarIdealLattice I)).reindex (finCongr hrk)
  choose b hb_mem hb_eq using fun i : Fin (finrank ℚ F) => (e i).2
  -- The Gram matrix `G_{i,j} = ⟪ι_F (b i), ι_F (b j)⟫_ℝ = (trace (b i * conj (b j)) : ℝ) / Δ`
  let M : Matrix (Fin (finrank ℚ F)) (Fin (finrank ℚ F)) ℚ :=
    Matrix.of fun i j => Algebra.trace ℚ F ((b i : F) * conj (b j : F))
  have hM_real : M.map (algebraMap ℚ ℝ) =
      scalarRootDiscr F • Matrix.gram ℝ (fun i => scalarArchEmb F (b i : F)) := by
    ext i j
    simp only [M, Matrix.map_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.gram_apply, scalarArchEmb_inner_eq_trace conj hconj]
    rw [eq_ratCast, mul_div_cancel₀ _ hΔ.ne']
  have hindep : LinearIndependent ℝ (fun i => scalarArchEmb F (b i : F)) := by
    have h := (hlat.isBasis e).indep
    convert h using 1
    funext i
    exact hb_eq i
  have hM_det_ne : M.det ≠ 0 := by
    intro h0
    have hreal0 : (M.map (algebraMap ℚ ℝ)).det = 0 := by
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, h0, map_zero]
    rw [hM_real, Matrix.det_smul] at hreal0
    have hpos := (posDef_gram_of_linearIndependent hindep).det_pos
    exact (mul_pos (pow_pos hΔ _) hpos).ne' hreal0
  -- Helper: `trace (conj z) = trace z`
  have htr_conj : ∀ z : F, Algebra.trace ℚ F (conj z) = Algebra.trace ℚ F z := by
    intro z
    apply (algebraMap ℚ ℂ).injective
    rw [eq_ratCast, eq_ratCast, trace_eq_sum (𝕜 := ℂ), trace_eq_sum (𝕜 := ℂ)]
    simp_rw [hconj, ← star_sum]
    rw [← trace_eq_sum (𝕜 := ℂ), Complex.star_def, map_ratCast]
  -- Every `w ∈ dual (scalarIdealLattice I)` equals `Δ • scalarArchConj (ι_F u)` for a unique `u ∈ F`
  -- such that `∀ x ∈ I, ∃ z : ℤ, (trace (u * x) : ℝ) = z`
  have dual_repr : ∀ w ∈ dual (scalarIdealLattice I),
      ∃ u : F, w = scalarRootDiscr F • scalarArchConj (scalarArchEmb F u) ∧
        ∀ x ∈ I, ∃ z : ℤ, Algebra.trace ℚ F (u * (x : F)) = z := by
    intro w hw
    rw [Euclid.mem_dual] at hw
    obtain ⟨hw_span, hw_int⟩ := hw
    have hspan_eq : linearSpan (scalarIdealLattice I) =
        Submodule.span ℝ (Set.range fun i => scalarArchEmb F (b i : F)) := by
      rw [(hlat.isBasis e).linearSpan_eq]
      congr 1
      ext v
      simp only [Set.mem_range]
      constructor <;> rintro ⟨i, rfl⟩ <;> exact ⟨i, by rw [← hb_eq i]; rfl⟩
    rw [hspan_eq, Submodule.mem_span_range_iff_exists_fun] at hw_span
    obtain ⟨c, hc⟩ := hw_span
    choose z hz using fun j : Fin (finrank ℚ F) =>
      hw_int (scalarArchEmb F (b j : F)) ⟨b j, hb_mem j, rfl⟩
    -- Solve `Mᵀ *ᵥ t = fun j => (z j : ℚ)` over `ℚ`
    let t : Fin (finrank ℚ F) → ℚ := Mᵀ⁻¹ *ᵥ fun j => (z j : ℚ)
    have hMt : Mᵀ *ᵥ t = fun j => (z j : ℚ) := by
      dsimp only [t]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (by
        rw [Matrix.det_transpose]; exact isUnit_iff_ne_zero.2 hM_det_ne), Matrix.one_mulVec]
    -- Show `c i = Δ * (t i : ℝ)` by uniqueness of solution in `ℝ`
    have hc_eq : ∀ i, c i = scalarRootDiscr F * (t i : ℝ) := by
      have h1 : (M.map (algebraMap ℚ ℝ))ᵀ *ᵥ (fun i => c i / scalarRootDiscr F) =
          fun j => (z j : ℝ) := by
        ext j
        rw [Matrix.mulVec, dotProduct]
        have hj := hz j
        rw [← hc, sum_inner] at hj
        rw [← hj]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Matrix.transpose_apply, hM_real, Matrix.smul_apply, smul_eq_mul,
          Matrix.gram_apply, real_inner_smul_left]
        rw [real_inner_comm]
        field_simp [hΔ.ne']
      have h2 : (M.map (algebraMap ℚ ℝ))ᵀ *ᵥ (fun i => (t i : ℝ)) = fun j => (z j : ℝ) := by
        ext j
        have htj := congrFun hMt j
        have := congrArg (algebraMap ℚ ℝ) htj
        simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply, M] using this
      have hdet_real : ((M.map (algebraMap ℚ ℝ))ᵀ).det ≠ 0 := by
        rw [Matrix.det_transpose, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
        exact Rat.cast_ne_zero.2 hM_det_ne
      have heq : (fun i => c i / scalarRootDiscr F) = fun i => (t i : ℝ) := by
        have hmul := congrArg ((M.map (algebraMap ℚ ℝ))ᵀ⁻¹ *ᵥ ·) (h1.trans h2.symm)
        rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
          Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hdet_real),
          Matrix.one_mulVec, Matrix.one_mulVec] at hmul
      intro i
      have hi := congrFun heq i
      exact ((div_eq_iff hΔ.ne').1 hi).trans (mul_comm _ _)
    -- Set `u' = ∑ i, t i • (b i : F)` and `u = conj u'`
    let u' : F := ∑ i, t i • (b i : F)
    let u : F := conj u'
    have hw_eq : w = scalarRootDiscr F • scalarArchEmb F u' := by
      rw [← hc]
      simp only [u', map_sum, map_smul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hc_eq i, ← Rat.cast_smul_eq_qsmul ℝ, smul_smul]
    have hw_conj : w = scalarRootDiscr F • scalarArchConj (scalarArchEmb F u) := by
      rw [hw_eq, hconj_emb, show conj u = u' from hconj_inv u']
    refine ⟨u, hw_conj, fun x hx => ?_⟩
    obtain ⟨k, hk⟩ := hw_int (scalarArchEmb F (x : F)) ⟨x, hx, rfl⟩
    refine ⟨k, ?_⟩
    have htr : (Algebra.trace ℚ F (u * (x : F)) : ℝ) = (k : ℝ) := by
      have h1 : Algebra.trace ℚ F (u * (x : F)) = Algebra.trace ℚ F (u' * conj (x : F)) := by
        have : u' * conj (x : F) = conj (u * (x : F)) := by
          rw [map_mul, show conj u = u' from hconj_inv u']
        rw [this, htr_conj]
      rw [h1, ← hk, hw_eq, real_inner_smul_left, scalarArchEmb_inner_eq_trace conj hconj,
        mul_div_cancel₀ _ hΔ.ne']
    exact_mod_cast htr
  -- Collect the elements `u ∈ F` into an `𝓞 F`-submodule `T` of `F`
  let T : Submodule (𝓞 F) F :=
    { carrier := {u : F | ∀ x ∈ I, ∃ z : ℤ, Algebra.trace ℚ F (u * (x : F)) = z}
      add_mem' := fun {u₁ u₂} h₁ h₂ x hx => by
        obtain ⟨z₁, hz₁⟩ := h₁ x hx
        obtain ⟨z₂, hz₂⟩ := h₂ x hx
        exact ⟨z₁ + z₂, by rw [add_mul, map_add, hz₁, hz₂]; push_cast; rfl⟩
      zero_mem' := fun x _ => ⟨0, by simp⟩
      smul_mem' := fun a {u} hu x hx => by
        have hax : a * x ∈ I := I.mul_mem_left a hx
        obtain ⟨z, hz⟩ := hu (a * x) hax
        exact ⟨z, by rw [Algebra.smul_def, mul_comm (algebraMap (𝓞 F) F a) u, mul_assoc, ← map_mul, hz]⟩ }
  -- Show `dual (scalarIdealLattice I) = Δ • linearImage scalarArchConj (T.map ι_F)`
  have hdual_eq : dual (scalarIdealLattice I) =
      scalarRootDiscr F • linearImage (scalarArchConj (F := F)).toLinearMap
        ((T.restrictScalars ℤ).map ((scalarArchEmb F).restrictScalars ℤ)) := by
    ext w
    simp only [Euclid.mem_smul, linearImage, Submodule.mem_map]
    constructor
    · intro hw
      obtain ⟨u, rfl, hu⟩ := dual_repr w hw
      exact ⟨scalarArchConj (scalarArchEmb F u), ⟨scalarArchEmb F u, ⟨u, hu, rfl⟩, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨_, ⟨u, hu, rfl⟩, rfl⟩, rfl⟩
      change scalarRootDiscr F • scalarArchConj (scalarArchEmb F u) ∈ dual (scalarIdealLattice I)
      rw [hconj_emb, Euclid.mem_dual]
      refine ⟨?_, ?_⟩
      · -- `Δ • ι_F (conj u) ∈ linearSpan (scalarIdealLattice I)`
        have hspan_top : (Submodule.span ℝ (Set.range fun i => scalarArchEmb F (b i : F))) =
            linearSpan (scalarIdealLattice I) := by
          rw [(hlat.isBasis e).linearSpan_eq]
          congr 1
          ext v; simp only [Set.mem_range]; constructor <;> rintro ⟨i, rfl⟩ <;> exact ⟨i, by rw [← hb_eq i]; rfl⟩
        -- Express `conj u` in the `ℚ`-basis `b` of `F`
        have hb_indep_Q : LinearIndependent ℚ (fun i => (b i : F)) := by
          have := hindep.restrict_scalars' ℚ
          exact LinearIndependent.of_comp (scalarArchEmb F) (by convert this using 1; rfl)
        have hb_span_Q : Submodule.span ℚ (Set.range fun i => (b i : F)) = ⊤ :=
          Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card hb_indep_Q, Fintype.card_fin])
        obtain ⟨q, hq⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 (hb_span_Q ▸ Submodule.mem_top : conj u ∈ _)
        rw [← hspan_top, ← hq, map_sum, Finset.smul_sum]
        refine Submodule.sum_mem _ fun i _ => ?_
        rw [map_smul, ← Rat.cast_smul_eq_qsmul ℝ, smul_smul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      · rintro _ ⟨x, hx, rfl⟩
        obtain ⟨z, hz⟩ := hu x hx
        refine ⟨z, ?_⟩
        change ⟪scalarRootDiscr F • scalarArchEmb F (conj u), scalarArchEmb F (x : F)⟫_ℝ = _
        rw [real_inner_smul_left, scalarArchEmb_inner_eq_trace conj hconj, mul_div_cancel₀ _ hΔ.ne',
          ← map_mul, htr_conj, hz]
        simp
  -- Clear denominators of a finite `ℤ`-basis of `dual (scalarIdealLattice I)` using the `ℚ`-basis `b`
  let ed := finBasis ℤ (dual (scalarIdealLattice I))
  have hmem_T : ∀ i, ∃ u ∈ T, (ed i : ScalarArchSpace F) = scalarRootDiscr F • scalarArchConj (scalarArchEmb F u) := by
    intro i
    obtain ⟨u, hu_eq, hu_mem⟩ := dual_repr (ed i) (ed i).2
    exact ⟨u, hu_mem, hu_eq⟩
  choose uT huT_mem huT_eq using hmem_T
  have hb_span_Q : Submodule.span ℚ (Set.range fun j => (b j : F)) = ⊤ := by
    have hb_indep_Q : LinearIndependent ℚ (fun j => (b j : F)) := by
      have := hindep.restrict_scalars' ℚ
      exact LinearIndependent.of_comp (scalarArchEmb F) (by convert this using 1; rfl)
    exact Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card hb_indep_Q, Fintype.card_fin])
  choose qT hqT using fun i =>
    (Submodule.mem_span_range_iff_exists_fun ℚ).1 (hb_span_Q ▸ Submodule.mem_top : uT i ∈ _)
  let dNat : ℕ := ∏ i, ∏ j, (qT i j).den
  have hdNat_pos : 0 < dNat :=
    Finset.prod_pos fun _ _ => Finset.prod_pos fun _ _ => (qT _ _).pos
  have hdNat_real : (0 : ℝ) < dNat := Nat.cast_pos.2 hdNat_pos
  have hclear : ∀ i, ∃ a : 𝓞 F, (a : F) = (dNat : F) * uT i := by
    intro i
    have hdvd (j : Fin (finrank ℚ F)) : (qT i j).den ∣ dNat :=
      (Finset.dvd_prod_of_mem (fun j => (qT i j).den) (Finset.mem_univ j)).trans
        (Finset.dvd_prod_of_mem (fun i => ∏ j, (qT i j).den) (Finset.mem_univ i))
    refine ⟨∑ j, ((dNat / (qT i j).den : ℕ) : 𝓞 F) * ((qT i j).num : 𝓞 F) * b j, ?_⟩
    rw [← hqT i, Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Algebra.smul_def, ← mul_assoc]
    congr 1
    have hq_eq : (dNat : ℚ) * qT i j = ((dNat / (qT i j).den : ℕ) : ℚ) * ((qT i j).num : ℚ) := by
      have hmul : ((dNat / (qT i j).den : ℕ) : ℚ) * ((qT i j).den : ℚ) = (dNat : ℚ) := by
        exact_mod_cast Nat.div_mul_cancel (hdvd j)
      rw [← hmul, mul_assoc, mul_comm ((qT i j).den : ℚ), Rat.mul_den_eq_num]
    have hq_F := congrArg (algebraMap ℚ F) hq_eq
    simpa [map_mul, map_natCast, map_intCast] using hq_F.symm
  -- Every `u ∈ T` satisfies `(dNat : F) * u ∈ 𝓞 F`
  have hT_int : ∀ u ∈ T, ∃ a : 𝓞 F, (a : F) = (dNat : F) * u := by
    intro u hu
    have hw : scalarRootDiscr F • scalarArchConj (scalarArchEmb F u) ∈ dual (scalarIdealLattice I) := by
      rw [hdual_eq]
      exact ⟨_, ⟨_, ⟨u, hu, rfl⟩, rfl⟩, rfl⟩
    have hrepr := ed.sum_repr ⟨_, hw⟩
    let coeffs := fun i => ed.repr ⟨_, hw⟩ i
    have hsum : scalarRootDiscr F • scalarArchConj (scalarArchEmb F u) =
        ∑ i, coeffs i • (ed i : ScalarArchSpace F) := by
      have h1 := congrArg Subtype.val hrepr.symm
      rw [AddSubmonoidClass.coe_finsetSum] at h1
      exact h1
    have hu_sum : u = ∑ i, (coeffs i : F) * uT i := by
      apply scalarArchEmb_injective
      apply scalarArchConj.injective
      apply smul_right_injective (ScalarArchSpace F) hΔ.ne'
      change scalarRootDiscr F • scalarArchConj (scalarArchEmb F u) =
        scalarRootDiscr F • scalarArchConj (scalarArchEmb F (∑ i, (coeffs i : F) * uT i))
      rw [hsum]
      simp only [huT_eq, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show (coeffs i : F) * uT i = (coeffs i : ℚ) • uT i by
            rw [Algebra.smul_def, map_intCast],
          map_smul, ← Rat.cast_smul_eq_qsmul ℝ, Rat.cast_intCast, map_smul, smul_comm,
          Int.cast_smul_eq_zsmul]
    choose aT haT using hclear
    refine ⟨∑ i, (coeffs i : 𝓞 F) * aT i, ?_⟩
    rw [hu_sum, Finset.mul_sum]
    change (algebraMap (𝓞 F) F) (∑ i, (coeffs i : 𝓞 F) * aT i) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (algebraMap (𝓞 F) F) (coeffs i : 𝓞 F) * (aT i : F) = (dNat : F) * ((coeffs i : F) * uT i)
    rw [haT i, map_intCast]
    ring
  -- Define the integral ideal `J = {a : 𝓞 F | ∃ u ∈ T, (a : F) = dNat * u}`
  let J : Ideal (𝓞 F) :=
    { carrier := {a : 𝓞 F | ∃ u ∈ T, (a : F) = (dNat : F) * u}
      add_mem' := fun {a₁ a₂} ⟨u₁, hu₁, h₁⟩ ⟨u₂, hu₂, h₂⟩ =>
        ⟨u₁ + u₂, T.add_mem hu₁ hu₂, by change (a₁ : F) + (a₂ : F) = _; rw [h₁, h₂, mul_add]⟩
      zero_mem' := ⟨0, T.zero_mem, by simp⟩
      smul_mem' := fun c {a} ⟨u, hu, h⟩ =>
        ⟨c • u, T.smul_mem c hu, by
          change (c : F) * (a : F) = (dNat : F) * ((c : F) * u)
          rw [h]
          ring⟩ }
  -- Show `(dNat : ℝ) • dual (scalarIdealLattice I) = Δ • linearImage scalarArchConj (scalarIdealLattice J)`
  have hscaled : (dNat : ℝ) • dual (scalarIdealLattice I) =
      scalarRootDiscr F • linearImage (scalarArchConj (F := F)).toLinearMap (scalarIdealLattice J) := by
    rw [hdual_eq, smul_comm]
    congr 1
    ext v
    simp only [Euclid.mem_smul, linearImage, Submodule.mem_map, scalarIdealLattice]
    constructor
    · rintro ⟨_, ⟨_, ⟨u, hu, rfl⟩, rfl⟩, rfl⟩
      obtain ⟨a, ha⟩ := hT_int u hu
      refine ⟨scalarArchEmb F (a : F), ⟨a, ⟨u, hu, ha⟩, rfl⟩, ?_⟩
      change scalarArchConj (scalarArchEmb F (a : F)) = (dNat : ℝ) • scalarArchConj (scalarArchEmb F u)
      rw [ha, show (dNat : F) * u = (dNat : ℚ) • u by rw [Algebra.smul_def, map_natCast],
        map_smul, ← Rat.cast_smul_eq_qsmul ℝ, Rat.cast_natCast, map_smul]
    · rintro ⟨_, ⟨a, ⟨u, hu, ha⟩, rfl⟩, rfl⟩
      refine ⟨scalarArchConj (scalarArchEmb F u), ⟨scalarArchEmb F u, ⟨u, hu, rfl⟩, rfl⟩, ?_⟩
      change (dNat : ℝ) • scalarArchConj (scalarArchEmb F u) = scalarArchConj (scalarArchEmb F (a : F))
      rw [ha, show (dNat : F) * u = (dNat : ℚ) • u by rw [Algebra.smul_def, map_natCast],
        map_smul, ← Rat.cast_smul_eq_qsmul ℝ, Rat.cast_natCast, map_smul]
  -- `J ≠ ⊥` because `dual (scalarIdealLattice I) ≠ ⊥`
  have hJ_ne : J ≠ ⊥ := by
    intro hbot
    have h0 : scalarIdealLattice J = ⊥ := by simp [scalarIdealLattice, hbot]
    have hbot' : scalarRootDiscr F • (⊥ : Submodule ℤ (ScalarArchSpace F)) = ⊥ := by
      rw [Euclid.smul_eq_linearImage, linearImage, Submodule.map_bot]
    rw [h0, linearImage, Submodule.map_bot, hbot'] at hscaled
    have hmem : (dNat : ℝ) • y ∈ (⊥ : Submodule ℤ (ScalarArchSpace F)) :=
      hscaled ▸ ⟨y, hy, rfl⟩
    rw [Submodule.mem_bot, smul_eq_zero] at hmem
    exact hmem.elim hdNat_real.ne' hy0
  -- Compare covolumes to get `absNorm J = dNat^n / (Δ^n * absNorm I)`
  have hcovol_eq : (dNat : ℝ) ^ finrank ℚ F / (Ideal.absNorm I : ℝ) =
      scalarRootDiscr F ^ finrank ℚ F * (Ideal.absNorm J : ℝ) := by
    have hcov := congrArg covolume hscaled
    have hJlat := scalarIdealLattice_isDiscrete J
    have hJiso := hJlat.isometric_map (scalarArchConj (F := F))
    rw [hlat.isLat_dual.covol_smul hdNat_real, hlat.rk_dual, hrk, hlat.covol_dual_eq,
      scalarIdealLattice_covol hI, mul_one_div,
      hJiso.isLat.covol_smul hΔ, hJiso.rk_eq, scalarIdealLattice_rank hJ_ne,
      hJiso.covol_eq, scalarIdealLattice_covol hJ_ne] at hcov
    exact hcov
  -- Now apply `scalarIdealLattice_minNorm_sq` to `J`!
  have hdy_mem : (dNat : ℝ) • y ∈ scalarRootDiscr F • linearImage (scalarArchConj (F := F)).toLinearMap (scalarIdealLattice J) :=
    hscaled ▸ ⟨y, hy, rfl⟩
  obtain ⟨_, ⟨v, hv, rfl⟩, hvy⟩ := hdy_mem
  change scalarRootDiscr F • scalarArchConj v = (dNat : ℝ) • y at hvy
  have hv0 : v ≠ 0 := by
    intro h0
    rw [h0, map_zero, smul_zero] at hvy
    exact (smul_ne_zero hdNat_real.ne' hy0) hvy.symm
  have hmin := scalarIdealLattice_minNorm_sq hJ_ne hv hv0
  have hnorm_y : (dNat : ℝ) ^ 2 * ‖y‖ ^ 2 = scalarRootDiscr F ^ 2 * ‖v‖ ^ 2 := by
    have h1 := congrArg (fun z => ‖z‖ ^ 2) hvy
    simp only [norm_smul, Real.norm_of_nonneg hΔ.le, Real.norm_of_nonneg hdNat_real.le,
      scalarArchConj.norm_map, mul_pow] at h1
    exact h1.symm
  -- Express `(absNorm J)^(1/n)` in terms of `dNat`, `Δ`, `(absNorm I)^(1/n)`
  have hJ_root : (Ideal.absNorm J : ℝ) ^ ((finrank ℚ F : ℝ)⁻¹) =
      (dNat : ℝ) / (scalarRootDiscr F * (Ideal.absNorm I : ℝ) ^ ((finrank ℚ F : ℝ)⁻¹)) := by
    have hJ_pos : (0 : ℝ) < Ideal.absNorm J :=
      Nat.cast_pos.2 (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 hJ_ne))
    refine (pow_left_inj₀ (Real.rpow_nonneg hJ_pos.le _) (by positivity)
      (Module.finrank_pos (R := ℚ) (M := F)).ne').1 ?_
    rw [Real.rpow_inv_natCast_pow hJ_pos.le (Module.finrank_pos (R := ℚ) (M := F)).ne',
      div_pow, mul_pow, Real.rpow_inv_natCast_pow hI_norm_pos.le (Module.finrank_pos (R := ℚ) (M := F)).ne',
      eq_div_iff (by positivity)]
    have hmul := (div_eq_iff hI_norm_pos.ne').1 hcovol_eq
    linarith [hmul, mul_comm (Ideal.absNorm J : ℝ) (scalarRootDiscr F ^ finrank ℚ F * (Ideal.absNorm I : ℝ))]
  -- Let's combine `hnorm_y`, `hmin`, `hJ_root`
  have hmul : (dNat : ℝ) ^ 2 * ((finrank ℚ F : ℝ) /
      (((Ideal.absNorm I : ℝ) ^ ((finrank ℚ F : ℝ)⁻¹)) ^ 2 * scalarRootDiscr F)) ≤
      (dNat : ℝ) ^ 2 * ‖y‖ ^ 2 := by
    rw [hnorm_y]
    have hstep := mul_le_mul_of_nonneg_left hmin (sq_nonneg (scalarRootDiscr F))
    refine le_trans ?_ hstep
    rw [hJ_root]
    have hI_root_ne : (Ideal.absNorm I : ℝ) ^ ((finrank ℚ F : ℝ)⁻¹) ≠ 0 :=
      (Real.rpow_pos_of_pos hI_norm_pos _).ne'
    field_simp [hΔ.ne', hI_root_ne]
    exact le_rfl
  exact le_of_mul_le_mul_left hmul (pow_pos hdNat_real 2)

end ShortestVectors

/-! ### Section 3: Shell-packing Gaussian mass bound -/

section ShellPacking

private theorem two_mul_add_three_le_five_pow (k : ℕ) (hk : 1 ≤ k) :
    2 * k + 3 ≤ 5 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have h1 : 1 ≤ 5 ^ m := Nat.one_le_pow m 5 (by norm_num)
    calc 2 * (m + 1) + 3 = (2 * m + 3) + 2 := by ring
      _ ≤ 5 ^ m + 2 := by omega
      _ ≤ 5 ^ m * 5 := by omega
      _ = 5 ^ (m + 1) := (pow_succ 5 m).symm

private theorem five_mul_exp_neg_pi_lt_one_third : 5 * Real.exp (-Real.pi) < 1 / 3 := by
  rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_div_iff₀ (Real.exp_pos _) (by norm_num)]
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have he : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h3 : (15 : ℝ) < Real.exp 3 := by
    have : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]
    have : (2.7 : ℝ) ^ 3 < Real.exp 1 ^ 3 := pow_lt_pow_left₀ he (by norm_num) (by norm_num)
    linarith [show (15 : ℝ) < (2.7 : ℝ) ^ 3 by norm_num]
  linarith [Real.exp_lt_exp.2 hpi]

/-- Shell-packing bound: if every nonzero vector of a rank-`n` discrete lattice `L` has norm at
least `l > 0` and `√n ≤ l / s`, then `gaussianMass s L ≤ 3 / 2`. -/
theorem gaussianMass_le_three_halves_of_minNorm
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {L : Submodule ℤ E} (h : IsDiscreteLattice L)
    {l s : ℝ} (hl : 0 < l) (hs : 0 < s)
    (hmin : ∀ x ∈ L, x ≠ 0 → l ≤ ‖x‖)
    (hratio : Real.sqrt (latticeRank L) ≤ l / s) :
    gaussianMass s (L : Set E) ≤ 3 / 2 := by
  classical
  set n := latticeRank L
  rcases Nat.eq_zero_or_pos n with hn0 | hn
  · have hbot : L = ⊥ := h.rk_eq_zero_iff.1 hn0
    rw [hbot, Submodule.bot_coe, gaussianMass, tsum_singleton, gaussianWeight_zero]
    norm_num
  -- Work inside `EuclideanSpace ℝ (Fin n)` via `h.orthonormalBasis.repr`
  let φ : linearSpan L ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) := h.orthonormalBasis.repr
  let μ : Measure (EuclideanSpace ℝ (Fin n)) := volume
  -- Define shells `S j = {x : L | j * l ≤ ‖x‖ < (j + 1) * l}`
  let S (j : ℕ) : Set L := {x : L | (j : ℝ) * l ≤ ‖(x : E)‖ ∧ ‖(x : E)‖ < ((j + 1 : ℕ) : ℝ) * l}
  -- Volume packing bound on any finite subset of `S j`
  have hcard_finset : ∀ (j : ℕ) (F : Finset L), (↑F : Set L) ⊆ S j → F.card ≤ (2 * j + 3) ^ n := by
    intro j F hF
    let lift (x : L) : EuclideanSpace ℝ (Fin n) := φ ⟨x, Submodule.subset_span x.2⟩
    have hdisj : Set.PairwiseDisjoint (↑F : Set L) (fun x => Metric.ball (lift x) (l / 2)) := by
      intro x _ y _ hxy
      apply Metric.ball_disjoint_ball
      have hne : (x : E) - (y : E) ≠ 0 := sub_ne_zero.2 (Subtype.coe_ne_coe.2 hxy)
      have hdist : dist (lift x) (lift y) = ‖(x : E) - (y : E)‖ := by
        rw [dist_eq_norm, ← map_sub, φ.norm_map]; rfl
      rw [hdist]
      linarith [hmin ((x : E) - (y : E)) (L.sub_mem x.2 y.2) hne]
    have hsub : (⋃ x ∈ F, Metric.ball (lift x) (l / 2)) ⊆
        Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ((((2 * j + 3 : ℕ) : ℝ)) * (l / 2)) := by
      intro z hz
      simp only [Set.mem_iUnion, Metric.mem_ball, dist_zero_right] at hz ⊢
      obtain ⟨x, hxF, hzx⟩ := hz
      have hxS := hF hxF
      have h1 : ‖z‖ ≤ ‖lift x‖ + ‖z - lift x‖ := norm_le_insert' z (lift x)
      have h2 : ‖z - lift x‖ < l / 2 := by rwa [← dist_eq_norm]
      have h3 : ‖lift x‖ < ((j + 1 : ℕ) : ℝ) * l := by
        dsimp only [lift]
        rw [φ.norm_map]
        exact hxS.2
      push_cast at h3 ⊢
      linarith
    have hmeas := measure_mono (μ := μ) hsub
    rw [measure_biUnion_finset hdisj (fun _ _ => Metric.isOpen_ball.measurableSet)] at hmeas
    have hball_eq (x : L) : μ (Metric.ball (lift x) (l / 2)) =
        μ (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (l / 2)) :=
      μ.addHaar_ball_center (lift x) (l / 2)
    simp_rw [hball_eq, Finset.sum_const, nsmul_eq_mul] at hmeas
    have hscale : μ (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ((((2 * j + 3 : ℕ) : ℝ)) * (l / 2))) =
        ENNReal.ofReal (((2 * j + 3 : ℕ) : ℝ)) ^ n *
          μ (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (l / 2)) := by
      have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
        ⟨⟨EuclideanSpace.single ⟨0, hn⟩ 1, 0, fun h0 => by
          have := congrFun (congrArg WithLp.ofLp h0) ⟨0, hn⟩
          simp at this⟩⟩
      simpa [ENNReal.ofReal_pow (by positivity : (0 : ℝ) ≤ 2 * (j : ℝ) + 3)] using
        μ.addHaar_ball_mul (0 : EuclideanSpace ℝ (Fin n))
          (by positivity : (0 : ℝ) ≤ (2 * j + 3 : ℕ)) (l / 2)
    rw [hscale] at hmeas
    have hb_pos : 0 < μ (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (l / 2)) :=
      _root_.Metric.measure_ball_pos μ (0 : EuclideanSpace ℝ (Fin n)) (by positivity)
    have hb_ne_top : μ (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (l / 2)) ≠ ⊤ :=
      MeasureTheory.measure_ball_lt_top.ne
    have hle_enn : (F.card : ℝ≥0∞) ≤ ENNReal.ofReal (((2 * j + 3 : ℕ) : ℝ)) ^ n :=
      (ENNReal.mul_le_mul_iff_left hb_pos.ne' hb_ne_top).1 hmeas
    rw [← ENNReal.ofReal_pow (Nat.cast_nonneg _), ← Nat.cast_pow, ENNReal.ofReal_natCast,
      Nat.cast_le] at hle_enn
    exact hle_enn
  -- Hence every `S j` is finite with cardinality `≤ (2 * j + 3) ^ n`
  have hS_fin (j : ℕ) : (S j).Finite := by
    by_contra hinf
    obtain ⟨F, hF_sub, hF_card⟩ := Set.Infinite.exists_subset_card_eq hinf ((2 * j + 3) ^ n + 1)
    have := hcard_finset j F hF_sub
    omega
  have hS_card (j : ℕ) : (hS_fin j).toFinset.card ≤ (2 * j + 3) ^ n :=
    hcard_finset j (hS_fin j).toFinset (by simp)
  -- `S 0 = {0}`
  have hS0 : (hS_fin 0).toFinset = {0} := by
    ext x
    simp only [Set.Finite.mem_toFinset, Finset.mem_singleton, S, Nat.cast_zero, zero_mul,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨_, hlt⟩
      by_contra hx0
      have hge := hmin x x.2 (Subtype.coe_ne_coe.2 hx0)
      push_cast at hlt
      linarith
    · rintro rfl
      simp [hl]
  -- Bound the tail sum by a geometric series
  let r : ℝ := (5 * Real.exp (-Real.pi)) ^ n
  have hr_nonneg : 0 ≤ r := by positivity
  have hr_lt : r < 1 / 3 := by
    have hbase : 5 * Real.exp (-Real.pi) < 1 / 3 := five_mul_exp_neg_pi_lt_one_third
    have hle : r ≤ 5 * Real.exp (-Real.pi) :=
      pow_le_of_le_one (by positivity) (by linarith) hn.ne'
    exact hle.trans_lt hbase
  have hr_lt1 : r < 1 := by linarith
  -- Partition `L` into the shells `S j`
  have hratio_sq : (n : ℝ) ≤ (l / s) ^ 2 := by
    have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hratio 2
    rwa [Real.sq_sqrt (Nat.cast_nonneg _)] at this
  have hshell_bound (k : ℕ) (hk : 1 ≤ k) :
      ∑ x ∈ (hS_fin k).toFinset, gaussianWeight s (x : E) ≤ r ^ k := by
    have hterm : ∀ x ∈ (hS_fin k).toFinset,
        gaussianWeight s (x : E) ≤ Real.exp (-Real.pi * n * k) := by
      intro x hx
      have hxS : x ∈ S k := (Set.Finite.mem_toFinset _).1 hx
      rw [gaussianWeight, Real.exp_le_exp]
      have h1 : (k : ℝ) ^ 2 * (l / s) ^ 2 ≤ ‖(x : E)‖ ^ 2 / s ^ 2 := by
        rw [div_pow, ← mul_div_assoc, ← mul_pow]
        exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hxS.1 2) (sq_nonneg s)
      have h2 : (k : ℝ) * (n : ℝ) ≤ (k : ℝ) ^ 2 * (l / s) ^ 2 := by
        have hk_sq : (k : ℝ) ≤ (k : ℝ) ^ 2 := by
          have : k ≤ k * k := Nat.le_mul_self k
          exact_mod_cast (by simpa [sq] using this)
        exact mul_le_mul hk_sq hratio_sq (Nat.cast_nonneg _) (sq_nonneg _)
      nlinarith [Real.pi_pos]
    calc ∑ x ∈ (hS_fin k).toFinset, gaussianWeight s (x : E)
        ≤ ∑ _x ∈ (hS_fin k).toFinset, Real.exp (-Real.pi * n * k) := Finset.sum_le_sum hterm
      _ = ((hS_fin k).toFinset.card : ℝ) * Real.exp (-Real.pi * n * k) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (((2 * k + 3) ^ n : ℕ) : ℝ) * Real.exp (-Real.pi * n * k) :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hS_card k)) (Real.exp_pos _).le
      _ ≤ (((5 ^ k) ^ n : ℕ) : ℝ) * Real.exp (-Real.pi * n * k) := by
            gcongr
            exact two_mul_add_three_le_five_pow k hk
      _ = r ^ k := by
            dsimp only [r]
            push_cast
            rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm k n,
              ← Real.exp_nat_mul]
            congr 1
            push_cast
            ring
  -- Sum over all finite subsets `F ⊆ L` to bound `gaussianMass s L`
  have hsum_ge : Summable (fun j : ℕ => r ^ (j + 1)) :=
    (summable_geometric_of_lt_one hr_nonneg hr_lt1).comp_injective Nat.succ_injective
  have htsum_ge : ∑' j : ℕ, r ^ (j + 1) ≤ 1 / 2 := by
    have heq : (∑' j : ℕ, r ^ (j + 1)) = r * ∑' j : ℕ, r ^ j := by
      simp_rw [pow_succ']
      exact tsum_mul_left
    rw [heq, tsum_geometric_of_lt_one hr_nonneg hr_lt1, ← div_eq_mul_inv,
      div_le_iff₀ (sub_pos.2 hr_lt1)]
    linarith
  have hfin_bound : ∀ F : Finset L, ∑ x ∈ F, gaussianWeight s (x : E) ≤ 1 + ∑' j : ℕ, r ^ (j + 1) := by
    intro F
    let N : ℕ := F.sup (fun x => ⌊‖(x : E)‖ / l⌋₊) + 1
    have hF_sub : F ⊆ (Finset.range N).biUnion (fun j => (hS_fin j).toFinset) := by
      intro x hxF
      rw [Finset.mem_biUnion]
      refine ⟨⌊‖(x : E)‖ / l⌋₊,
        Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := fun x : L => ⌊‖(x : E)‖ / l⌋₊) hxF)), ?_⟩
      rw [Set.Finite.mem_toFinset]
      refine ⟨?_, ?_⟩
      · exact (le_div_iff₀ hl).1 (Nat.floor_le (div_nonneg (norm_nonneg _) hl.le))
      · exact (div_lt_iff₀ hl).1 (by push_cast; exact Nat.lt_floor_add_one _)
    have hbiUnion_le : ∀ M : ℕ,
        ∑ x ∈ (Finset.range M).biUnion (fun j => (hS_fin j).toFinset), gaussianWeight s (x : E) ≤
          ∑ j ∈ Finset.range M, ∑ x ∈ (hS_fin j).toFinset, gaussianWeight s (x : E) := by
      intro M
      induction M with
      | zero => simp
      | succ k ih =>
        rw [Finset.range_add_one, Finset.biUnion_insert, Finset.sum_insert Finset.notMem_range_self]
        have hu := Finset.sum_union_inter
          (s₁ := (hS_fin k).toFinset)
          (s₂ := (Finset.range k).biUnion (fun j => (hS_fin j).toFinset))
          (f := fun x : L => gaussianWeight s (x : E))
        have hinter : 0 ≤ ∑ x ∈ (hS_fin k).toFinset ∩ (Finset.range k).biUnion (fun j => (hS_fin j).toFinset),
            gaussianWeight s (x : E) :=
          Finset.sum_nonneg fun _ _ => (gaussianWeight_pos ..).le
        linarith
    calc ∑ x ∈ F, gaussianWeight s (x : E)
        ≤ ∑ x ∈ (Finset.range N).biUnion (fun j => (hS_fin j).toFinset), gaussianWeight s (x : E) :=
          Finset.sum_le_sum_of_subset_of_nonneg hF_sub (fun _ _ _ => (gaussianWeight_pos ..).le)
      _ ≤ ∑ j ∈ Finset.range N, ∑ x ∈ (hS_fin j).toFinset, gaussianWeight s (x : E) :=
          hbiUnion_le N
      _ = (∑ x ∈ (hS_fin 0).toFinset, gaussianWeight s (x : E)) +
          ∑ j ∈ Finset.range (N - 1), ∑ x ∈ (hS_fin (j + 1)).toFinset, gaussianWeight s (x : E) := by
            have hN : N = (N - 1) + 1 := by omega
            conv_lhs => rw [hN, Finset.sum_range_succ']
            ring
      _ ≤ 1 + ∑ j ∈ Finset.range (N - 1), r ^ (j + 1) := by
            rw [hS0, Finset.sum_singleton, ZeroMemClass.coe_zero, gaussianWeight_zero]
            gcongr with j _
            exact hshell_bound (j + 1) (Nat.succ_pos j)
      _ ≤ 1 + ∑' j : ℕ, r ^ (j + 1) := by
            gcongr
            exact hsum_ge.sum_le_tsum (Finset.range (N - 1)) (fun _ _ => pow_nonneg hr_nonneg _)
  have hmass_le : gaussianMass s (L : Set E) ≤ 1 + ∑' j : ℕ, r ^ (j + 1) := by
    rw [gaussianMass]
    exact (summable_gaussianWeight_subset h hs subset_rfl).tsum_le_of_sum_le hfin_bound
  linarith

private theorem scalarGaussianMass_width_bound {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {L : Submodule ℤ E} (h : IsDiscreteLattice L)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (mass : gaussianMass s (L : Set E) ≤ 3 / 2) :
    2 / 3 * gaussianMass t (L : Set E) ≤ max 1 (t / s) ^ latticeRank L := by
  rcases le_total t s with le | le
  · rw [max_eq_left ((div_le_one hs).2 le), one_pow]
    linarith [gaussianMass_mono_width h ht le]
  · have scale := (rhoSet_mul_le h hs ((one_le_div hs).2 le)).2
    rw [div_mul_cancel₀ _ hs.ne'] at scale
    rw [max_eq_right ((one_le_div hs).2 le)]
    nlinarith [pow_pos (div_pos ht hs) (latticeRank L)]

/-- Equation (53) of the paper: two-regime Gaussian mass upper bound for `ι_F(I)`. -/
theorem scalarIdealLattice_mass_ranges
    {F : Type} [Field F] [NumberField F]
    (conj : F →+* F) (hconj : ∀ (v : Place F ℂ) x, v (conj x) = star (v x))
    {T : ℝ} (hT : Real.sqrt (scalarRootDiscr F) ≤ T)
    {I : Ideal (𝓞 F)} (hI : I ≠ ⊥) {s : ℝ} (hs : 0 < s) :
    let n := finrank ℚ F
    let a := (Ideal.absNorm I : ℝ) ^ ((n : ℝ)⁻¹)
    2 / 3 * gaussianMass s (scalarIdealLattice I : Set (ScalarArchSpace F)) ≤ max 1 (T * s / a) ^ n ∧
    2 / 3 * gaussianMass s (scalarIdealLattice I : Set (ScalarArchSpace F)) ≤ max (s / a) T ^ n := by
  dsimp only
  set n := finrank ℚ F
  set a := (Ideal.absNorm I : ℝ) ^ ((n : ℝ)⁻¹)
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 Module.finrank_pos
  have hΔ : 0 < scalarRootDiscr F := scalarRootDiscr_pos
  have hT_pos : 0 < T := (Real.sqrt_pos.2 hΔ).trans_le hT
  have hI_pos : (0 : ℝ) < Ideal.absNorm I :=
    Nat.cast_pos.2 (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 hI))
  have ha : 0 < a := Real.rpow_pos_of_pos hI_pos _
  have hapow : a ^ n = (Ideal.absNorm I : ℝ) :=
    Real.rpow_inv_natCast_pow hI_pos.le (Module.finrank_pos (R := ℚ) (M := F)).ne'
  have hL := scalarIdealLattice_isDiscrete I
  have hr := scalarIdealLattice_rank hI
  -- Primal bound: `gaussianMass (a / T) (ι_F I) ≤ 3 / 2`
  have hprimal : gaussianMass (a / T) (scalarIdealLattice I : Set (ScalarArchSpace F)) ≤ 3 / 2 := by
    apply gaussianMass_le_three_halves_of_minNorm hL
      (l := Real.sqrt (n * a ^ 2 / scalarRootDiscr F)) (by positivity) (div_pos ha hT_pos)
    · intro x hx hx0
      have := scalarIdealLattice_minNorm_sq hI hx hx0
      exact Real.sqrt_le_iff.2 ⟨norm_nonneg x, this⟩
    · rw [hr, div_div_eq_mul_div, Real.sqrt_div (by positivity),
        Real.sqrt_mul (by positivity), Real.sqrt_sq ha.le]
      have hsqΔ : 0 < Real.sqrt (scalarRootDiscr F) := Real.sqrt_pos.2 hΔ
      have heq : Real.sqrt n * a / Real.sqrt (scalarRootDiscr F) * T / a =
          Real.sqrt n * (T / Real.sqrt (scalarRootDiscr F)) := by
        field_simp [ha.ne', hsqΔ.ne']
      rw [heq]
      exact le_mul_of_one_le_right (Real.sqrt_nonneg _) ((one_le_div hsqΔ).2 hT)
  -- Dual bound: `gaussianMass (1 / (a * T)) (dual (ι_F I)) ≤ 3 / 2`
  have hdual : gaussianMass (1 / (a * T)) (dual (scalarIdealLattice I) : Set (ScalarArchSpace F)) ≤ 3 / 2 := by
    apply gaussianMass_le_three_halves_of_minNorm hL.isLat_dual
      (l := Real.sqrt (n / (a ^ 2 * scalarRootDiscr F))) (by positivity) (by positivity)
    · intro y hy hy0
      have := scalarIdealLattice_dual_minNorm_sq conj hconj hI hy hy0
      exact Real.sqrt_le_iff.2 ⟨norm_nonneg y, this⟩
    · rw [hL.rk_dual, hr, Real.sqrt_div hn.le, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha.le]
      have hsqΔ : 0 < Real.sqrt (scalarRootDiscr F) := Real.sqrt_pos.2 hΔ
      have heq : Real.sqrt n / (a * Real.sqrt (scalarRootDiscr F)) / (1 / (a * T)) =
          Real.sqrt n * (T / Real.sqrt (scalarRootDiscr F)) := by
        field_simp [ha.ne', hsqΔ.ne', hT_pos.ne']
      rw [heq]
      exact le_mul_of_one_le_right (Real.sqrt_nonneg _) ((one_le_div hsqΔ).2 hT)
  -- Deduce the two regimes
  have first := scalarGaussianMass_width_bound hL (div_pos ha hT_pos) hs hprimal
  have second := scalarGaussianMass_width_bound hL.isLat_dual (by positivity) (inv_pos.2 hs) hdual
  rw [hr, div_div_eq_mul_div, mul_comm s] at first
  refine ⟨first, ?_⟩
  rw [gaussianMass_eq_dual hL hs, hr, scalarIdealLattice_covol hI, ← hapow, ← div_pow, mul_left_comm]
  refine (mul_le_mul_of_nonneg_left second (by positivity)).trans_eq ?_
  rw [hL.rk_dual, hr, ← mul_pow, mul_max_of_nonneg _ _ (by positivity), mul_one]
  have heq : s / a * (s⁻¹ / (1 / (a * T))) = T := by
    field_simp [ha.ne', hs.ne', hT_pos.ne']
  rw [heq]

end ShellPacking

/-! ### Section 4: Expected Gaussian mass and divisor-sum bound for prime `q` -/

section ExpectedMassAndDivisors

variable {F : Type} [Field F] [NumberField F]

/-- Cardinality of `PrimeResidue F q` is `q ^ n`. -/
private theorem scalarResidue_card (q : ℕ) : Nat.card (PrimeResidue F q) = q ^ finrank ℚ F := by
  change Ideal.absNorm (Ideal.span {(q : 𝓞 F)}) = _
  rw [absNorm_span_natCast, RingOfIntegers.rank]

open scoped Classical in
/-- Probability that `(x, y) ∈ 𝓞 F × 𝓞 F` satisfies `A * x ≡ y (mod q)` for uniform `A ∈ R/qR`. -/
theorem scalarPublic_probability {q : ℕ} [NeZero q] (x y : 𝓞 F) :
    let I := Ideal.span ({x, (q : 𝓞 F)} : Set (𝓞 F))
    (MLWE.unif (PrimeResidue F q)).real {A | A * primeReduce F q x = primeReduce F q y} =
      if y ∈ I then (Ideal.absNorm I : ℝ) / (q : ℝ) ^ finrank ℚ F else 0 := by
  classical
  dsimp only
  let I := Ideal.span ({x, (q : 𝓞 F)} : Set (𝓞 F))
  have hle : Ideal.span {(q : 𝓞 F)} ≤ I :=
    Ideal.span_le.2 (Set.singleton_subset_iff.2 (Ideal.subset_span (by simp)))
  have hker : RingHom.ker (primeReduce F q) = Ideal.span {(q : 𝓞 F)} := Ideal.mk_ker
  have hmem_map : ∀ z : 𝓞 F, primeReduce F q z ∈ I.map (primeReduce F q) ↔ z ∈ I := by
    intro z
    rw [← Ideal.mem_comap, Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
      show Ideal.comap (primeReduce F q) ⊥ = Ideal.span {(q : 𝓞 F)} from hker,
      sup_eq_left.mpr hle]
  let mulX : PrimeResidue F q →+ PrimeResidue F q :=
    AddMonoidHom.mk' (fun A => A * primeReduce F q x) (fun _ _ => add_mul ..)
  have hrange : Set.range mulX = (I.map (primeReduce F q) : Set (PrimeResidue F q)) := by
    ext r
    have hmap : I.map (primeReduce F q) = Ideal.span {primeReduce F q x} := by
      have hI_eq : I = Ideal.span {x} ⊔ Ideal.span {(q : 𝓞 F)} := by
        rw [← Ideal.span_union, Set.singleton_union]
      rw [hI_eq, Ideal.map_sup, (Ideal.map_eq_bot_iff_le_ker _).2 hker.ge, sup_bot_eq,
        Ideal.map_span, Set.image_singleton]
    rw [hmap, SetLike.mem_coe, Ideal.mem_span_singleton, Set.mem_range]
    constructor
    · rintro ⟨A, rfl⟩
      exact ⟨A, mul_comm _ _⟩
    · rintro ⟨A, rfl⟩
      exact ⟨A, mul_comm _ _⟩
  have hlaw : HasLaw mulX (uniformOn (I.map (primeReduce F q) : Set (PrimeResidue F q)))
      (MLWE.unif (PrimeResidue F q)) := hrange ▸ MLWE.hasLaw_unif_range mulX
  have hl := hlaw.measureReal_eq (p := (· = primeReduce F q y)) .of_discrete
  change (MLWE.unif (PrimeResidue F q)).real {A | mulX A = primeReduce F q y} = _
  rw [hl, uniformOn_real, Set.ofPred_eq_eq_singleton]
  have hs : Function.Surjective (primeReduce F q) := Ideal.Quotient.mk_surjective
  have hi : (I.toAddSubgroup.map (primeReduce F q).toAddMonoidHom).index = Ideal.absNorm I :=
    I.toAddSubgroup.index_map_eq hs (hker.trans_le hle)
  have hcard : Nat.card (I.map (primeReduce F q)) * Ideal.absNorm I = q ^ finrank ℚ F := by
    rw [← scalarResidue_card (F := F) q,
      ← (I.toAddSubgroup.map (primeReduce F q).toAddMonoidHom).card_mul_index, hi]
    exact congrArg (· * _) (Nat.card_congr (.subtypeEquivRight fun _ => Ideal.mem_map_iff_of_surjective _ hs))
  split_ifs with hy
  · rw [Set.inter_eq_right.2 (Set.singleton_subset_iff.2 ((hmem_map y).2 hy))]
    have h0 : (Ideal.absNorm I : ℝ) ≠ 0 := by
      exact_mod_cast right_ne_zero_of_mul (hcard ▸ pow_ne_zero _ (NeZero.ne q))
    change _ = (Ideal.absNorm I : ℝ) / (q : ℝ) ^ finrank ℚ F
    rw [← Nat.cast_pow, ← hcard]
    simp [div_mul_cancel_right₀ h0]
  · rw [Set.inter_singleton_eq_empty.2 ((hmem_map y).not.2 hy)]
    simp

/-- Helper: `gaussianMass` of an injective image as an `ENNReal` tsum. -/
private theorem scalarGaussianMass_image {M E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Submodule ℤ E} (h : IsDiscreteLattice X)
    {f : M → E} (hf : Function.Injective f) {Z : Set M}
    (image : (X : Set E) = f '' Z) {s : ℝ} (hs : 0 < s) :
    ENNReal.ofReal (gaussianMass s (X : Set E)) =
      ∑' x, Z.indicator (fun x => ENNReal.ofReal (gaussianWeight s (f x))) x := by
  rw [← _root_.tsum_subtype, gaussianMass,
    ENNReal.ofReal_tsum_of_nonneg (fun _ => (gaussianWeight_pos ..).le)
      (summable_gaussianWeight_subset h hs subset_rfl), image]
  exact tsum_image (fun y => ENNReal.ofReal (gaussianWeight s y)) hf.injOn

/-- Expected Gaussian mass of the scalar public lattice over uniform `A ∈ PrimeResidue F q`. -/
theorem scalarPublicLattice_expectedMass_le {q : ℕ} [NeZero q] {s : ℝ} (hs : 0 < s) :
    let publicWeight : Fin 2 → ℚ := ![1, 1]
    let pos : ∀ j : Fin 2, 0 < publicWeight j := fun j => by fin_cases j <;> norm_num [publicWeight]
    let Λ (A : PrimeResidue F q) :=
      recoveryGraphLattice (fun (_ : Fin 1) (_ : Fin 1) => A)
        (finSumFinEquiv (m := 1) (n := 1)).symm (recoveryWeightMetric publicWeight pos)
    ∫ A, gaussianMass s (imageZ (scalarProdEmb F 2).toAddMonoidHom (Λ A).carrierModule : Set (ScalarProdSpace F 2))
          ∂MLWE.unif (PrimeResidue F q) ≤
      ∑ I ∈ divisorsOf (Ideal.span {(q : 𝓞 F)}),
        ((Ideal.absNorm I : ℝ) / (q : ℝ) ^ finrank ℚ F) *
          gaussianMass s (scalarIdealLattice I : Set (ScalarArchSpace F)) ^ 2 := by
  classical
  dsimp only
  let publicWeight : Fin 2 → ℚ := ![1, 1]
  let pos : ∀ j : Fin 2, 0 < publicWeight j := fun j => by fin_cases j <;> norm_num [publicWeight]
  let Λ (A : PrimeResidue F q) :=
    recoveryGraphLattice (fun (_ : Fin 1) (_ : Fin 1) => A)
      (finSumFinEquiv (m := 1) (n := 1)).symm (recoveryWeightMetric publicWeight pos)
  let embPair : (𝓞 F × 𝓞 F) → ScalarProdSpace F 2 :=
    fun p => scalarProdEmb F 2 ![ (p.1 : F), (p.2 : F) ]
  have hembPair_inj : Function.Injective embPair := by
    intro p₁ p₂ hp
    have h := scalarProdEmb_injective (F := F) 2 hp
    exact Prod.ext
      (IsFractionRing.injective (𝓞 F) F (congrFun h 0))
      (IsFractionRing.injective (𝓞 F) F (congrFun h 1))
  have himage (A : PrimeResidue F q) :
      (imageZ (scalarProdEmb F 2).toAddMonoidHom (Λ A).carrierModule : Set (ScalarProdSpace F 2)) =
        embPair '' {p : 𝓞 F × 𝓞 F | A * primeReduce F q p.1 = primeReduce F q p.2} := by
    let M_A : Matrix (Fin 1) (Fin 1) (PrimeResidue F q) := fun _ _ => A
    ext v
    simp only [SetLike.mem_coe, mem_imageZ, Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨z, ⟨w, hw, rfl⟩, rfl⟩
      refine ⟨(w (.inl 0), w (.inr 0)), ?_, ?_⟩
      · have h0 := congrFun (mem_primePublicCarrier (A := M_A).1 hw) 0
        simpa [M_A, Matrix.mulVec, dotProduct] using h0
      · dsimp only [embPair]
        apply congrArg (scalarProdEmb F 2)
        funext i
        fin_cases i <;> rfl
    · rintro ⟨⟨x, y⟩, hxy, rfl⟩
      refine ⟨![(x : F), (y : F)], ?_, rfl⟩
      refine ⟨Sum.elim ![x] ![y], ?_, ?_⟩
      · change Sum.elim ![x] ![y] ∈ primePublicCarrier M_A
        rw [mem_primePublicCarrier]
        funext i
        fin_cases i
        simpa [M_A, Matrix.mulVec, dotProduct] using hxy
      · funext i
        fin_cases i <;> rfl
  have hweight (p : 𝓞 F × 𝓞 F) :
      gaussianWeight s (embPair p) =
        gaussianWeight s (scalarArchEmb F (p.1 : F)) * gaussianWeight s (scalarArchEmb F (p.2 : F)) := by
    simp only [gaussianWeight, embPair, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two,
      scalarProdEmb_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      add_div, mul_add, Real.exp_add]
  have harch_inj : Function.Injective (fun x : 𝓞 F => scalarArchEmb F (x : F)) :=
    scalarArchEmb_injective.comp (IsFractionRing.injective (𝓞 F) F)
  have hterm_nonneg (I : Ideal (𝓞 F)) :
      0 ≤ ((Ideal.absNorm I : ℝ) / (q : ℝ) ^ finrank ℚ F) *
        gaussianMass s (scalarIdealLattice I : Set (ScalarArchSpace F)) ^ 2 := by
    positivity
  have hcount : Countable (𝓞 F) := (Module.finBasis ℤ (𝓞 F)).equivFun.injective.countable
  let μ := MLWE.unif (PrimeResidue F q)
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ => gaussianMass_nonneg ..)
    Measurable.of_discrete.aestronglyMeasurable]
  refine ENNReal.toReal_le_of_le_ofReal (Finset.sum_nonneg fun _ _ => hterm_nonneg _) ?_
  have hmass (A : PrimeResidue F q) :
      ENNReal.ofReal (gaussianMass s (imageZ (scalarProdEmb F 2).toAddMonoidHom (Λ A).carrierModule : Set (ScalarProdSpace F 2))) =
        ∑' p : 𝓞 F × 𝓞 F, {p : 𝓞 F × 𝓞 F | A * primeReduce F q p.1 = primeReduce F q p.2}.indicator
          (fun p => ENNReal.ofReal (gaussianWeight s (embPair p))) p :=
    scalarGaussianMass_image (scalarProdEmb_isDiscrete (Λ A).finitelyGenerated) hembPair_inj (himage A) hs
  calc
    _ = ∫⁻ A, ∑' p : 𝓞 F × 𝓞 F,
          {A | A * primeReduce F q p.1 = primeReduce F q p.2}.indicator
            (fun _ => ENNReal.ofReal (gaussianWeight s (embPair p))) A ∂μ := by
      refine lintegral_congr fun A => (hmass A).trans (tsum_congr fun p => ?_)
      rfl
    _ = ∑' p : 𝓞 F × 𝓞 F,
          ENNReal.ofReal (gaussianWeight s (embPair p)) *
            μ {A | A * primeReduce F q p.1 = primeReduce F q p.2} := by
      rw [lintegral_tsum fun _ => Measurable.of_discrete.aemeasurable]
      exact tsum_congr fun _ => lintegral_indicator_const .of_discrete _
    _ ≤ ∑' p : 𝓞 F × 𝓞 F, ∑ I ∈ divisorsOf (Ideal.span {(q : 𝓞 F)}),
          ENNReal.ofReal ((Ideal.absNorm I : ℝ) / (q : ℝ) ^ finrank ℚ F) *
            ((I : Set (𝓞 F)).indicator (fun x => ENNReal.ofReal (gaussianWeight s (scalarArchEmb F (x : F)))) p.1 *
             (I : Set (𝓞 F)).indicator (fun x => ENNReal.ofReal (gaussianWeight s (scalarArchEmb F (x : F)))) p.2) := by
      refine ENNReal.tsum_le_tsum fun p => ?_
      let Ip := Ideal.span ({p.1, (q : 𝓞 F)} : Set (𝓞 F))
      have hIp_mem : Ip ∈ divisorsOf (Ideal.span {(q : 𝓞 F)}) :=
        (mem_divisorsOf (span_natCast_ne_bot (NeZero.ne q).bot_lt)).2
          (Ideal.dvd_iff_le.2 (Ideal.span_le.2 (Set.singleton_subset_iff.2 (Ideal.subset_span (by simp)))))
      refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) hIp_mem)
      rw [← ofReal_measureReal, scalarPublic_probability]
      split_ifs with hy
      · have hx : p.1 ∈ Ip := Ideal.subset_span (by simp)
        have hy' : p.2 ∈ Ip := hy
        simp only [Set.indicator_of_mem hx, Set.indicator_of_mem hy']
        rw [mul_comm, hweight, ENNReal.ofReal_mul (gaussianWeight_pos ..).le]
      · simp
    _ = _ := by
      rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable,
        ENNReal.ofReal_sum_of_nonneg fun _ _ => hterm_nonneg _]
      refine Finset.sum_congr rfl fun I _ => ?_
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_prod', ENNReal.ofReal_mul (by positivity),
        sq, ENNReal.ofReal_mul (gaussianMass_nonneg ..)]
      simp_rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
      have hI_mass : ENNReal.ofReal (gaussianMass s (scalarIdealLattice I : Set (ScalarArchSpace F))) =
          ∑' x : 𝓞 F, (I : Set (𝓞 F)).indicator
            (fun x => ENNReal.ofReal (gaussianWeight s (scalarArchEmb F (x : F)))) x :=
        scalarGaussianMass_image (scalarIdealLattice_isDiscrete I) harch_inj (Z := (I : Set (𝓞 F))) rfl hs
      rw [hI_mass]

/-- Complementary-divisor bijection for `divisorsOf (span {q})`. -/
private theorem scalar_sum_complementary_norm {q : ℕ} (hq : q ≠ 0) :
    ∑ I ∈ divisorsOf (Ideal.span {(q : 𝓞 F)}), (Ideal.absNorm I : ℝ) / (q : ℝ) ^ finrank ℚ F =
      ∑ I ∈ divisorsOf (Ideal.span {(q : 𝓞 F)}), (Ideal.absNorm I : ℝ)⁻¹ := by
  have modNe := span_natCast_ne_bot (R := 𝓞 F) hq.bot_lt
  choose f hf using fun I (h : I ∈ divisorsOf (Ideal.span {(q : 𝓞 F)})) =>
    exists_eq_mul_right_of_dvd ((mem_divisorsOf modNe).1 h)
  have hn I h : (q : ℝ) ^ finrank ℚ F = (Ideal.absNorm I : ℝ) * Ideal.absNorm (f I h) := by
    exact_mod_cast (scalarResidue_card (F := F) q).symm.trans
      ((congrArg Ideal.absNorm (hf I h)).trans (map_mul ..))
  have hnz I h : (Ideal.absNorm I : ℝ) ≠ 0 ∧ (Ideal.absNorm (f I h) : ℝ) ≠ 0 :=
    mul_ne_zero_iff.1 ((hn I h).symm.trans_ne (by positivity))
  have hm I h : f I h ∈ divisorsOf (Ideal.span {(q : 𝓞 F)}) :=
    (mem_divisorsOf modNe).2 (hf I h ▸ dvd_mul_left ..)
  have hi I h : f (f I h) (hm I h) = I :=
    mul_left_cancel₀ (Ideal.absNorm_eq_zero_iff.not.1 (Nat.cast_ne_zero.1 (hnz I h).2))
      ((hf _ _).symm.trans ((hf I h).trans (mul_comm ..)))
  refine Finset.sum_bij' f f hm hm hi hi fun I h => ?_
  rw [hn I h]
  field_simp [(hnz I h).1]

/-- For prime `q`, the number of ideal divisors of `q 𝓞_F` is at most `2 ^ n`, and if `n + 1 ≤ q`,
the sum of reciprocal norms is at most `exp 1`. -/
theorem scalarPrime_divisor_bounds {q : ℕ} [hq : Fact q.Prime]
    (hq_n : finrank ℚ F + 1 ≤ q) :
    (divisorsOf (Ideal.span {(q : 𝓞 F)})).card ≤ 2 ^ finrank ℚ F ∧
      ∑ I ∈ divisorsOf (Ideal.span {(q : 𝓞 F)}), (Ideal.absNorm I : ℝ)⁻¹ ≤ Real.exp 1 := by
  classical
  let 𝔮 : Ideal (𝓞 F) := Ideal.span {(q : 𝓞 F)}
  have h𝔮_ne : 𝔮 ≠ ⊥ := span_natCast_ne_bot hq.out.pos
  let P := (UniqueFactorizationMonoid.normalizedFactors 𝔮).toFinset
  let e (𝔭 : Ideal (𝓞 F)) := (UniqueFactorizationMonoid.normalizedFactors 𝔮).count 𝔭
  have hP_prime : ∀ 𝔭 ∈ P, Prime 𝔭 := fun 𝔭 h𝔭 =>
    UniqueFactorizationMonoid.prime_of_normalized_factor 𝔭 (Multiset.mem_toFinset.1 h𝔭)
  have hP_e_pos : ∀ 𝔭 ∈ P, 1 ≤ e 𝔭 := fun 𝔭 h𝔭 =>
    Nat.one_le_iff_ne_zero.2 (Multiset.count_ne_zero.2 (Multiset.mem_toFinset.1 h𝔭))
  -- Factor `q ^ n = ∏ 𝔭 ∈ P, (absNorm 𝔭) ^ (e 𝔭)`
  have hfac_norm : q ^ finrank ℚ F = ∏ 𝔭 ∈ P, Ideal.absNorm 𝔭 ^ e 𝔭 := by
    have h1 := Ideal.prod_normalizedFactors_eq_self h𝔮_ne
    have h2 := congrArg Ideal.absNorm h1
    rw [show Ideal.absNorm 𝔮 = q ^ finrank ℚ F from scalarResidue_card (F := F) q] at h2
    rw [← h2, Finset.prod_multiset_count, map_prod]
    refine Finset.prod_congr rfl fun 𝔭 _ => map_pow ..
  -- For each `𝔭 ∈ P`, `q ∣ absNorm 𝔭`, hence `q ≤ absNorm 𝔭`
  have hP_norm_ge : ∀ 𝔭 ∈ P, q ≤ Ideal.absNorm 𝔭 := by
    intro 𝔭 h𝔭
    have hp := hP_prime 𝔭 h𝔭
    have hne1 : Ideal.absNorm 𝔭 ≠ 1 := by
      intro h1
      exact hp.not_isUnit (Ideal.isUnit_iff.2 (Ideal.absNorm_eq_one_iff.1 h1))
    have hdvd : Ideal.absNorm 𝔭 ∣ q ^ finrank ℚ F := by
      rw [hfac_norm]
      exact (dvd_pow_self _ (Nat.one_le_iff_ne_zero.1 (hP_e_pos 𝔭 h𝔭))).trans
        (Finset.dvd_prod_of_mem _ h𝔭)
    obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hq.out).1 hdvd
    have hk_pos : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with rfl | hpos
      · exact absurd (by simpa using hk) hne1
      · exact hpos
    rw [hk]
    exact Nat.le_self_pow (Nat.one_le_iff_ne_zero.1 hk_pos) q
  -- `∑ 𝔭 ∈ P, e 𝔭 ≤ n`
  have hsum_e : ∑ 𝔭 ∈ P, e 𝔭 ≤ finrank ℚ F := by
    have hpow : q ^ (∑ 𝔭 ∈ P, e 𝔭) ≤ q ^ finrank ℚ F := by
      rw [hfac_norm, ← Finset.prod_pow_eq_pow_sum]
      exact Finset.prod_le_prod fun 𝔭 h𝔭 => Nat.pow_le_pow_left (hP_norm_ge 𝔭 h𝔭) _
    exact (Nat.pow_le_pow_iff_right hq.out.one_lt).1 hpow
  constructor
  · -- Cardinality bound: `#(divisorsOf 𝔮) = ∏ (e 𝔭 + 1) ≤ ∏ 2^(e 𝔭) = 2^(∑ e 𝔭) ≤ 2^n`
    rw [card_divisorsOf h𝔮_ne]
    calc ∏ 𝔭 ∈ P, (e 𝔭 + 1)
        ≤ ∏ 𝔭 ∈ P, 2 ^ e 𝔭 := Finset.prod_le_prod fun 𝔭 _ => Nat.succ_le_of_lt Nat.lt_two_pow_self
      _ = 2 ^ (∑ 𝔭 ∈ P, e 𝔭) := Finset.prod_pow_eq_pow_sum P e 2
      _ ≤ 2 ^ finrank ℚ F := Nat.pow_le_pow_right (by norm_num) hsum_e
  · -- Reciprocal norm sum bound via `divisorSum_le_prod_primes`
    let g : Ideal (𝓞 F) →* ℝ :=
      { toFun := fun I => (Ideal.absNorm I : ℝ)⁻¹
        map_one' := by simp
        map_mul' := fun I J => by rw [map_mul, Nat.cast_mul, mul_inv] }
    have hg0 : ∀ I, 0 ≤ g I := fun I => inv_nonneg.2 (Nat.cast_nonneg _)
    have hg1 : ∀ 𝔭, Prime 𝔭 → g 𝔭 < 1 := by
      intro 𝔭 hp
      have hne0 : Ideal.absNorm 𝔭 ≠ 0 := Ideal.absNorm_eq_zero_iff.not.2 hp.ne_zero
      have hne1 : Ideal.absNorm 𝔭 ≠ 1 := fun h1 =>
        hp.not_isUnit (Ideal.isUnit_iff.2 (Ideal.absNorm_eq_one_iff.1 h1))
      have hgt1 : (1 : ℝ) < Ideal.absNorm 𝔭 := by exact_mod_cast (show 1 < Ideal.absNorm 𝔭 by omega)
      exact inv_lt_one_of_one_lt₀ hgt1
    have hds := divisorSum_le_prod_primes hg0 hg1 h𝔮_ne
    change ∑ I ∈ divisorsOf 𝔮, (Ideal.absNorm I : ℝ)⁻¹ ≤
      ∏ 𝔭 ∈ P, (1 - (Ideal.absNorm 𝔭 : ℝ)⁻¹)⁻¹ at hds
    have hq_gt1 : (1 : ℝ) < q := by exact_mod_cast hq.out.one_lt
    have hfac_le : ∀ 𝔭 ∈ P, (1 - (Ideal.absNorm 𝔭 : ℝ)⁻¹)⁻¹ ≤ Real.exp (1 / ((q : ℝ) - 1)) := by
      intro 𝔭 h𝔭
      have hle_q : (q : ℝ) ≤ Ideal.absNorm 𝔭 := Nat.cast_le.2 (hP_norm_ge 𝔭 h𝔭)
      have hinv : (Ideal.absNorm 𝔭 : ℝ)⁻¹ ≤ (q : ℝ)⁻¹ :=
        inv_anti₀ (by linarith) hle_q
      have h1 : (1 - (Ideal.absNorm 𝔭 : ℝ)⁻¹)⁻¹ ≤ (1 - (q : ℝ)⁻¹)⁻¹ :=
        inv_anti₀ (sub_pos.2 (inv_lt_one_of_one_lt₀ hq_gt1)) (sub_le_sub_left hinv 1)
      have h2 : (1 - (q : ℝ)⁻¹)⁻¹ = 1 / ((q : ℝ) - 1) + 1 := by
        have hq0 : (q : ℝ) ≠ 0 := by linarith
        have hq1 : (q : ℝ) - 1 ≠ 0 := by linarith
        field_simp [hq0, hq1]
        ring
      exact h1.trans (h2.symm ▸ Real.add_one_le_exp (1 / ((q : ℝ) - 1)))
    have hP_card : P.card ≤ finrank ℚ F := by
      calc P.card = ∑ _𝔭 ∈ P, 1 := by simp
        _ ≤ ∑ 𝔭 ∈ P, e 𝔭 := Finset.sum_le_sum hP_e_pos
        _ ≤ finrank ℚ F := hsum_e
    calc ∑ I ∈ divisorsOf 𝔮, (Ideal.absNorm I : ℝ)⁻¹
        ≤ ∏ 𝔭 ∈ P, (1 - (Ideal.absNorm 𝔭 : ℝ)⁻¹)⁻¹ := hds
      _ ≤ ∏ _𝔭 ∈ P, Real.exp (1 / ((q : ℝ) - 1)) :=
            Finset.prod_le_prod₀ (fun 𝔭 h𝔭 => inv_nonneg.2 (sub_nonneg.2 (hg1 𝔭 (hP_prime 𝔭 h𝔭)).le)) hfac_le
      _ = Real.exp ((P.card : ℝ) * (1 / ((q : ℝ) - 1))) := by
            rw [Finset.prod_const, ← Real.exp_nat_mul]
      _ ≤ Real.exp 1 := by
            apply Real.exp_le_exp.2
            rw [mul_one_div, div_le_one (by linarith)]
            have : (P.card : ℝ) ≤ finrank ℚ F := Nat.cast_le.2 hP_card
            have : (finrank ℚ F : ℝ) + 1 ≤ q := by exact_mod_cast hq_n
            linarith

/-- Total divisor-sum bound: `𝔼_A [gaussianMass (√q) (L_A)] ≤ (9/4) * (2 * exp 1 + 1)`. -/
theorem scalarPublicMass_sum_le
    (conj : F →+* F) (hconj : ∀ (v : Place F ℂ) x, v (conj x) = star (v x))
    {q : ℕ} [hq : Fact q.Prime]
    (hq_n : finrank ℚ F + 1 ≤ q)
    {T : ℝ} (hT_discr : Real.sqrt (scalarRootDiscr F) ≤ T)
    (hq_T : 2 * T ^ 2 ≤ Real.sqrt q) :
    ∑ I ∈ divisorsOf (Ideal.span {(q : 𝓞 F)}),
        ((Ideal.absNorm I : ℝ) / (q : ℝ) ^ finrank ℚ F) *
          gaussianMass (Real.sqrt q) (scalarIdealLattice I : Set (ScalarArchSpace F)) ^ 2 ≤
      (9 / 4 : ℝ) * (2 * Real.exp 1 + 1) := by
  set n := finrank ℚ F
  set s := Real.sqrt q
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.2 hq.out.pos
  have hs : 0 < s := Real.sqrt_pos.2 hq_pos
  have hs_sq : s ^ 2 = (q : ℝ) := Real.sq_sqrt hq_pos.le
  have hT_pos : 0 < T := (Real.sqrt_pos.2 scalarRootDiscr_pos).trans_le hT_discr
  let β : ℝ := (T ^ 2 / s) ^ n
  have hbound : ∀ I ∈ divisorsOf (Ideal.span {(q : 𝓞 F)}),
      ((Ideal.absNorm I : ℝ) / (q : ℝ) ^ n) *
        gaussianMass s (scalarIdealLattice I : Set (ScalarArchSpace F)) ^ 2 ≤
      (9 / 4 : ℝ) * ((Ideal.absNorm I : ℝ)⁻¹ + (Ideal.absNorm I : ℝ) / (q : ℝ) ^ n + β) := by
    intro I hI
    have modNe := span_natCast_ne_bot (R := 𝓞 F) hq.out.pos
    have dvd := (mem_divisorsOf modNe).1 hI
    have hI_ne : I ≠ ⊥ := ne_zero_of_dvd_ne_zero modNe dvd
    have hI_pos : (0 : ℝ) < Ideal.absNorm I :=
      Nat.cast_pos.2 (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 hI_ne))
    set a := (Ideal.absNorm I : ℝ) ^ ((n : ℝ)⁻¹)
    have ha : 0 < a := Real.rpow_pos_of_pos hI_pos _
    have hapow : a ^ n = (Ideal.absNorm I : ℝ) :=
      Real.rpow_inv_natCast_pow hI_pos.le (Module.finrank_pos (R := ℚ) (M := F)).ne'
    obtain ⟨f, g⟩ := scalarIdealLattice_mass_ranges conj hconj hT_discr hI_ne hs
    have hterm_of (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v)
        (h1 : 2 / 3 * gaussianMass s (scalarIdealLattice I : Set (ScalarArchSpace F)) ≤ u ^ n)
        (h2 : 2 / 3 * gaussianMass s (scalarIdealLattice I : Set (ScalarArchSpace F)) ≤ v ^ n) :
        ((Ideal.absNorm I : ℝ) / (q : ℝ) ^ n) *
          gaussianMass s (scalarIdealLattice I : Set (ScalarArchSpace F)) ^ 2 ≤
        (9 / 4 : ℝ) * ((a / q) * u * v) ^ n := by
      have hm := gaussianMass_nonneg s (scalarIdealLattice I : Set (ScalarArchSpace F))
      have hm1 : gaussianMass s (scalarIdealLattice I : Set (ScalarArchSpace F)) ≤ 3 / 2 * u ^ n := by linarith
      have hm2 : gaussianMass s (scalarIdealLattice I : Set (ScalarArchSpace F)) ≤ 3 / 2 * v ^ n := by linarith
      calc ((Ideal.absNorm I : ℝ) / (q : ℝ) ^ n) *
            gaussianMass s (scalarIdealLattice I : Set (ScalarArchSpace F)) ^ 2
          = ((Ideal.absNorm I : ℝ) / (q : ℝ) ^ n) *
              (gaussianMass s (scalarIdealLattice I : Set (ScalarArchSpace F)) *
               gaussianMass s (scalarIdealLattice I : Set (ScalarArchSpace F))) := by rw [sq]
        _ ≤ ((Ideal.absNorm I : ℝ) / (q : ℝ) ^ n) * ((3 / 2 * u ^ n) * (3 / 2 * v ^ n)) := by
              gcongr
        _ = (9 / 4 : ℝ) * ((a / q) * u * v) ^ n := by
              rw [← hapow, ← div_pow, mul_pow, mul_pow]
              ring
    by_cases hsmall : a ≤ s / T
    · have hle : T ≤ s / a := (le_div_comm₀ ha hT_pos).1 hsmall
      rw [max_eq_left hle] at g
      refine (hterm_of (s / a) (s / a) (by positivity) (by positivity) g g).trans ?_
      have heq : (a / q) * (s / a) * (s / a) = a⁻¹ := by
        have : s * s = (q : ℝ) := by rw [← sq, hs_sq]
        field_simp [ha.ne', hq_pos.ne']
        linarith
      rw [heq, inv_pow, hapow]
      gcongr
      linarith [show (0 : ℝ) ≤ (Ideal.absNorm I : ℝ) / (q : ℝ) ^ n by positivity,
        show (0 : ℝ) ≤ β by positivity]
    · by_cases hbig : T * s ≤ a
      · have hle : T * s / a ≤ 1 := (div_le_one ha).2 hbig
        rw [max_eq_left hle] at f
        refine (hterm_of 1 1 zero_le_one zero_le_one f f).trans ?_
        rw [mul_one, mul_one, div_pow, hapow]
        gcongr
        linarith [show (0 : ℝ) ≤ (Ideal.absNorm I : ℝ)⁻¹ by positivity,
          show (0 : ℝ) ≤ β by positivity]
      · have hle1 : s / a ≤ T := (div_le_comm₀ ha hT_pos).2 (le_of_not_ge hsmall)
        have hle2 : 1 ≤ T * s / a := (one_le_div ha).2 (le_of_not_ge hbig)
        rw [max_eq_right hle1] at g
        rw [max_eq_right hle2] at f
        refine (hterm_of T (T * s / a) hT_pos.le (by positivity) g f).trans ?_
        have heq : (a / q) * T * (T * s / a) = T ^ 2 / s := by
          have : s * s = (q : ℝ) := by rw [← sq, hs_sq]
          field_simp [ha.ne', hq_pos.ne', hs.ne']
          linarith
        rw [heq]
        gcongr
        linarith [show (0 : ℝ) ≤ (Ideal.absNorm I : ℝ)⁻¹ by positivity,
          show (0 : ℝ) ≤ (Ideal.absNorm I : ℝ) / (q : ℝ) ^ n by positivity]
  obtain ⟨hcard, hrecip⟩ := scalarPrime_divisor_bounds (F := F) hq_n
  calc ∑ I ∈ divisorsOf (Ideal.span {(q : 𝓞 F)}),
          ((Ideal.absNorm I : ℝ) / (q : ℝ) ^ n) *
            gaussianMass s (scalarIdealLattice I : Set (ScalarArchSpace F)) ^ 2
      ≤ ∑ I ∈ divisorsOf (Ideal.span {(q : 𝓞 F)}),
          (9 / 4 : ℝ) * ((Ideal.absNorm I : ℝ)⁻¹ + (Ideal.absNorm I : ℝ) / (q : ℝ) ^ n + β) :=
        Finset.sum_le_sum hbound
    _ = (9 / 4 : ℝ) *
          ((∑ I ∈ divisorsOf (Ideal.span {(q : 𝓞 F)}), (Ideal.absNorm I : ℝ)⁻¹) +
           (∑ I ∈ divisorsOf (Ideal.span {(q : 𝓞 F)}), (Ideal.absNorm I : ℝ) / (q : ℝ) ^ n) +
           ((divisorsOf (Ideal.span {(q : 𝓞 F)})).card : ℝ) * β) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
          Finset.sum_const, nsmul_eq_mul]
    _ ≤ (9 / 4 : ℝ) * (2 * Real.exp 1 + 1) := by
        rw [scalar_sum_complementary_norm hq.out.ne_zero]
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        have hmid : ((divisorsOf (Ideal.span {(q : 𝓞 F)})).card : ℝ) * β ≤ 1 := by
          have h1 : ((divisorsOf (Ideal.span {(q : 𝓞 F)})).card : ℝ) ≤ (2 : ℝ) ^ n := by
            exact_mod_cast hcard
          calc ((divisorsOf (Ideal.span {(q : 𝓞 F)})).card : ℝ) * β
              ≤ (2 : ℝ) ^ n * (T ^ 2 / s) ^ n := mul_le_mul_of_nonneg_right h1 (by positivity)
            _ = (2 * T ^ 2 / s) ^ n := by rw [← mul_pow, mul_div_assoc]
            _ ≤ 1 ^ n := pow_le_pow_left₀ (by positivity) ((div_le_one hs).2 hq_T) n
            _ = 1 := one_pow n
        linarith

end ExpectedMassAndDivisors

/-! ### Section 5: Main theorem — Lemma 20 (Scalar public determinant concentration) -/

/-- **Lemma 20 (Scalar public determinant concentration)**: for every subfield
`F = cyclotomicFixedField K generators` of `K = ℚ(ζ_m)` (`m ≥ 2`), prime `q` with
`finrank ℚ F + 1 ≤ q` and `2 * (20 * m)^2 ≤ √q`, and `η > 0`, the probability over uniform
`A ∈ R/qR` that the unit-covolume minimum normalized determinant of the scalar public graph
lattice is at most `exp (-η) * √q` is at most `(9/4) * (2 * exp 1 + 1) * exp (-η * n)`. -/
theorem scalarPublicLattice_concentration
    {m : ℕ} [NeZero m] (hm : 2 ≤ m)
    {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {m} ℚ K]
    (generators : List (ZMod m)ˣ)
    {q : ℕ} [hq : Fact q.Prime]
    (hq_n : Module.finrank ℚ (cyclotomicFixedField K generators) + 1 ≤ q)
    (hq_T : 2 * (20 * (m : ℝ)) ^ 2 ≤ Real.sqrt q)
    {η : ℝ} (hη : 0 < η) :
    let F := cyclotomicFixedField K generators
    let n := Module.finrank ℚ F
    let publicWeight : Fin 2 → ℚ := ![1, 1]
    let pos : ∀ j : Fin 2, 0 < publicWeight j := fun j => by fin_cases j <;> norm_num [publicWeight]
    let Λ (A : PrimeResidue F q) :=
      recoveryGraphLattice (fun (_ : Fin 1) (_ : Fin 1) => A)
        (finSumFinEquiv (m := 1) (n := 1)).symm (recoveryWeightMetric publicWeight pos)
    (MLWE.unif (PrimeResidue F q)).real {A | recoveryDeterminant (Λ A) ≤ Real.exp (-η) * Real.sqrt q} ≤
      (9 / 4 : ℝ) * (2 * Real.exp 1 + 1) * Real.exp (-η * n) := by
  dsimp only
  let F := cyclotomicFixedField K generators
  let n := Module.finrank ℚ F
  let publicWeight : Fin 2 → ℚ := ![1, 1]
  let pos : ∀ j : Fin 2, 0 < publicWeight j := fun j => by fin_cases j <;> norm_num [publicWeight]
  let Λ (A : PrimeResidue F q) :=
    recoveryGraphLattice (fun (_ : Fin 1) (_ : Fin 1) => A)
      (finSumFinEquiv (m := 1) (n := 1)).symm (recoveryWeightMetric publicWeight pos)
  have : NeZero q := ⟨hq.out.ne_zero⟩
  have hn_pos : 0 < n := Module.finrank_pos
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.2 hq.out.pos
  have hs : 0 < Real.sqrt q := Real.sqrt_pos.2 hq_pos
  -- Step 1: Bound `√Δ ≤ 20 * m` via `cyclotomic_subfield_discr_bound`
  have hdiscr_le : scalarRootDiscr F ≤ (m : ℝ) := by
    have hle := cyclotomic_subfield_discr_bound (K := K) (m := m) F
    have hreal : |(NumberField.discr F : ℝ)| ≤ (m : ℝ) ^ n := by
      exact_mod_cast (show |NumberField.discr F| ≤ (m : ℤ) ^ n by
        rw [← Int.natCast_natAbs]; exact_mod_cast hle)
    refine (pow_le_pow_iff_left₀ scalarRootDiscr_pos.le (Nat.cast_nonneg m) hn_pos.ne').1 ?_
    rw [scalarRootDiscr_pow]
    exact hreal
  have hT_discr : Real.sqrt (scalarRootDiscr F) ≤ 20 * (m : ℝ) := by
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    have hsq : Real.sqrt (scalarRootDiscr F) ≤ (m : ℝ) :=
      (Real.sqrt_le_sqrt hdiscr_le).trans (Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩)
    linarith
  -- Step 2: Obtain `conj` from `recoverySubfield_conj` and bound expected Gaussian mass
  obtain ⟨conj, hconj⟩ := recoverySubfield_conj (K := K) (generators := generators)
  have hexpect :
      ∫ A, gaussianMass (Real.sqrt q)
            (imageZ (scalarProdEmb F 2).toAddMonoidHom (Λ A).carrierModule : Set (ScalarProdSpace F 2))
            ∂MLWE.unif (PrimeResidue F q) ≤
        (9 / 4 : ℝ) * (2 * Real.exp 1 + 1) :=
    (scalarPublicLattice_expectedMass_le (F := F) (q := q) hs).trans
      (scalarPublicMass_sum_le conj hconj hq_n hT_discr hq_T)
  -- Step 3: Event inclusion via Poisson summation on the minimizing `𝓞 F`-submodule
  have hmetric_eq : recoveryWeightMetric (F := F) publicWeight pos = scalarUnitMetric 2 := by
    ext v i j
    fin_cases i <;> fin_cases j <;> simp [recoveryWeightMetric, scalarUnitMetric, publicWeight]
  have hsub :
      {A : PrimeResidue F q | recoveryDeterminant (Λ A) ≤ Real.exp (-η) * Real.sqrt q} ⊆
        {A : PrimeResidue F q | Real.exp (η * n) ≤
          gaussianMass (Real.sqrt q)
            (imageZ (scalarProdEmb F 2).toAddMonoidHom (Λ A).carrierModule : Set (ScalarProdSpace F 2))} := by
    intro A hA
    have : (Λ A).Full := recoveryGraphLattice_full _ _ _ hq.out.ne_zero
    have hrank_pos : 0 < (Λ A).rank := by rw [(Λ A).rk_fin]; norm_num
    let W := (Λ A).degree.term 1
    have hW_fg : W.val.FG := (Λ A).fg_of_le W.property.le
    have hlen_pos : 0 < (Λ A).degree.len := by
      by_contra! h
      have eq := (Λ A).degree.len_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h)
      have ranks := congrArg (Λ A).degree.rk eq
      rw [(Λ A).degree.rk_bot, (Λ A).degree_rk_top] at ranks
      omega
    have hs_pos : 0 < moduleRank W.val := by
      have h := (Λ A).degree.rk_strictMono ((Λ A).degree.term_lt_term (i := 0) Nat.zero_lt_one hlen_pos)
      rw [Degree.term_zero, (Λ A).degree.rk_bot] at h
      exact h
    let Y_L := imageZ (scalarProdEmb F 2).toAddMonoidHom W.val
    let Λ_L := imageZ (scalarProdEmb F 2).toAddMonoidHom (Λ A).carrierModule
    have hY_lat : IsDiscreteLattice Y_L := scalarProdEmb_isDiscrete hW_fg
    have hΛ_lat : IsDiscreteLattice Λ_L := scalarProdEmb_isDiscrete (Λ A).finitelyGenerated
    have hY_rk : latticeRank Y_L = moduleRank W.val * n := scalarProdEmb_rank hW_fg
    have hY_covol : covolume Y_L = recoveryDeterminant (Λ A) ^ latticeRank Y_L := by
      rw [scalarProdEmb_covol hW_fg, hY_rk, recoveryDeterminant, recovery_first_slope (Λ A) hrank_pos,
        EReal.toReal_coe, ← Real.exp_nat_mul]
      congr 1
      change -(↑n * (scalarUnitMetric (F := F) 2).degree W.val) =
        (↑(moduleRank W.val * n) : ℝ) * -((Λ A).metric.degree W.val / moduleRank W.val)
      have hdeg_eq : (Λ A).metric.degree W.val = (scalarUnitMetric (F := F) 2).degree W.val := by
        change (recoveryWeightMetric publicWeight pos).degree W.val = _
        rw [hmetric_eq]
      rw [hdeg_eq]
      have hs_ne : (moduleRank W.val : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hs_pos.ne'
      push_cast
      field_simp [hs_ne]
    have hcovol_le : covolume Y_L ≤ Real.exp (-η * latticeRank Y_L) * Real.sqrt q ^ latticeRank Y_L := by
      rw [hY_covol]
      calc recoveryDeterminant (Λ A) ^ latticeRank Y_L
          ≤ (Real.exp (-η) * Real.sqrt q) ^ latticeRank Y_L :=
            pow_le_pow_left₀ (Real.exp_pos _).le hA _
        _ = Real.exp (-η * latticeRank Y_L) * Real.sqrt q ^ latticeRank Y_L := by
            rw [mul_pow, ← Real.exp_nat_mul, mul_comm (latticeRank Y_L : ℝ) (-η)]
    have hnr_le : (n : ℝ) ≤ latticeRank Y_L := by
      rw [hY_rk]
      exact_mod_cast Nat.le_mul_of_pos_left n hs_pos
    calc Real.exp (η * n)
        ≤ Real.exp (η * latticeRank Y_L) := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hnr_le hη.le)
      _ = Real.sqrt q ^ latticeRank Y_L /
            (Real.exp (-η * latticeRank Y_L) * Real.sqrt q ^ latticeRank Y_L) := by
          rw [mul_comm (Real.exp _), div_mul_eq_div_div, div_self (pow_pos hs _).ne',
            one_div, neg_mul, Real.exp_neg, inv_inv]
      _ ≤ Real.sqrt q ^ latticeRank Y_L / covolume Y_L :=
          div_le_div_of_nonneg_left (pow_nonneg hs.le _) hY_lat.covol_pos hcovol_le
      _ ≤ gaussianMass (Real.sqrt q) (Y_L : Set (ScalarProdSpace F 2)) :=
          pow_div_covol_le_gaussianMass hY_lat hs
      _ ≤ gaussianMass (Real.sqrt q) (Λ_L : Set (ScalarProdSpace F 2)) :=
          gaussianMass_mono hΛ_lat hs (imageZ_mono W.property.le) subset_rfl
  -- Step 4: Markov's inequality
  have hmarkov := (mul_meas_ge_le_integral_of_nonneg
    (μ := MLWE.unif (PrimeResidue F q))
    (.of_forall fun _ => gaussianMass_nonneg ..) .of_finite (Real.exp (η * n))).trans hexpect
  have hmono : (MLWE.unif (PrimeResidue F q)).real
      {A | recoveryDeterminant (Λ A) ≤ Real.exp (-η) * Real.sqrt q} ≤
      (MLWE.unif (PrimeResidue F q)).real
      {A | Real.exp (η * n) ≤ gaussianMass (Real.sqrt q)
        (imageZ (scalarProdEmb F 2).toAddMonoidHom (Λ A).carrierModule : Set (ScalarProdSpace F 2))} :=
    measureReal_mono hsub
  have hbound : Real.exp (η * n) *
      (MLWE.unif (PrimeResidue F q)).real
        {A | recoveryDeterminant (Λ A) ≤ Real.exp (-η) * Real.sqrt q} ≤
      (9 / 4 : ℝ) * (2 * Real.exp 1 + 1) :=
    (mul_le_mul_of_nonneg_left hmono (Real.exp_pos _).le).trans hmarkov
  have hres := (le_div_iff₀' (Real.exp_pos (η * n))).2 hbound
  rwa [div_eq_mul_inv, ← Real.exp_neg, ← neg_mul] at hres

end PrimeFiltration
