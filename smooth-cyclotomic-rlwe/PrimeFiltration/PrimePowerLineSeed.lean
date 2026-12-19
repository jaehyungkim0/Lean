import PrimeFiltration.PeriodLineMajorization
import PrimeFiltration.PrimePowerInverseEmbedding

namespace PrimeFiltration

open QL QL.P01 Module NumberField Matrix Finset OneField RankOne
open scoped MatrixOrder

variable {p n : ℕ} {F : Type} [Field F] [NumberField F]
    {θ : Basis (Fin n) ℚ F} {T : Fin n → Fin n → Fin n → ℚ}

theorem periodLineGram_eq_of_table (hT : IsMultiplicationTable θ T)
    (h : Fin n → ℚ) (C : Matrix (Fin n) (Fin n) ℚ) (i j : Fin n) :
    periodLineGram T h C i j =
      Algebra.trace ℚ F (θ.equivFun.symm h * θ.equivFun.symm (C i) * θ.equivFun.symm (C j)) := by
  dsimp only [periodLineGram]
  rw [periodRegular_eq_of_table hT, ← Algebra.trace_eq_matrix_trace θ,
    decode_periodProduct_of_table hT, decode_periodProduct_of_table hT]

private theorem periodLineCoordinates_eq (C : Matrix (Fin n) (Fin n) ℚ) (u : Fin n → ℚ) :
    θ.equivFun.symm (Cᵀ *ᵥ u) = ∑ j, u j • θ.equivFun.symm (C j) := by
  have eq : Cᵀ *ᵥ u = ∑ j, u j • C j := by
    funext a
    simp [mulVec, dotProduct, mul_comm]
  rw [eq, map_sum]
  simp only [map_smul]

private theorem periodTracePair (h : F) (a : Fin n → F) (u : Fin n → ℚ) (j : Fin n) :
    Algebra.trace ℚ F (h * (∑ i, u i • a i) * a j) =
      ∑ i, u i * Algebra.trace ℚ F (h * a j * a i) := by
  rw [mul_comm _ (a j), ← mul_assoc, Finset.mul_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_smul_comm, map_smul, smul_eq_mul, mul_comm (a j) h]

theorem periodLineGram_quad_of_table (hT : IsMultiplicationTable θ T)
    (h : Fin n → ℚ) (C : Matrix (Fin n) (Fin n) ℚ) (u : Fin n → ℚ) :
    u ⬝ᵥ (periodLineGram T h C *ᵥ u) =
      Algebra.trace ℚ F (θ.equivFun.symm h * (θ.equivFun.symm (Cᵀ *ᵥ u))^2) := by
  let y := θ.equivFun.symm (Cᵀ *ᵥ u)
  change _ = Algebra.trace ℚ F (_ * y^2)
  rw [pow_two, ← mul_assoc]
  nth_rw 2 [show y = ∑ i, u i • θ.equivFun.symm (C i) from periodLineCoordinates_eq C u]
  rw [Finset.mul_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_smul_comm, map_smul, smul_eq_mul]
  congr 1
  change _ = Algebra.trace ℚ F (θ.equivFun.symm h * θ.equivFun.symm (Cᵀ *ᵥ u) * θ.equivFun.symm (C i))
  rw [periodLineCoordinates_eq, periodTracePair]
  have gram (j : Fin n) : Algebra.trace ℚ F (θ.equivFun.symm h * θ.equivFun.symm (C i) * θ.equivFun.symm (C j)) =
      periodLineGram T h C i j := (periodLineGram_eq_of_table hT h C i j).symm
  simp_rw [gram]
  change (∑ j, periodLineGram T h C i j * u j) = ∑ j, u j * periodLineGram T h C i j
  exact Finset.sum_congr rfl fun j _ => mul_comm (periodLineGram T h C i j) (u j)

theorem periodLineWeights_eq_of_table (hT : IsMultiplicationTable θ T)
    (h : Fin n → ℚ) (C : Matrix (Fin n) (Fin n) ℚ) (z : Fin n → ℤ)
    (j : Fin n)
    (nonzero : (periodLineGram T h C).det ≠ 0) :
    let G := periodLineGram T h C
    let y := θ.equivFun.symm (Cᵀ *ᵥ periodLineWeights G z)
    Algebra.trace ℚ F (θ.equivFun.symm h * y * θ.equivFun.symm (C j)) = z j := by
  let G := periodLineGram T h C
  change Algebra.trace ℚ F (_ * θ.equivFun.symm (Cᵀ *ᵥ periodLineWeights G z) * _) = _
  rw [periodLineCoordinates_eq, periodTracePair]
  have gram (l : Fin n) : Algebra.trace ℚ F (θ.equivFun.symm h * θ.equivFun.symm (C j) * θ.equivFun.symm (C l)) =
      G j l := (periodLineGram_eq_of_table hT h C j l).symm
  simp_rw [gram]
  have e := congrFun (show G *ᵥ periodLineWeights G z = (fun i => (z i : ℚ)) by
    rw [periodLineWeights, mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr nonzero), one_mulVec]) j
  simpa only [mulVec, dotProduct, mul_comm] using e

theorem periodLineFinish_spec_of_table (hT : IsMultiplicationTable θ T)
    (h : Fin n → ℚ) (C : Matrix (Fin n) (Fin n) ℚ) (z : Fin n → ℤ)
    (nonzero : (periodLineGram T h C).det ≠ 0) :
    let G := periodLineGram T h C
    let H := θ.equivFun.symm h
    let y := θ.equivFun.symm (Cᵀ *ᵥ periodLineWeights G z)
    let q := (fun i => (z i : ℚ)) ⬝ᵥ periodLineWeights G z
    θ.equivFun.symm (periodLineFinish p T h C z).1 = ((p:F) * (H*y))^2 ∧
      Algebra.trace ℚ F (H*y^2) = q := by
  let G := periodLineGram T h C
  let u := periodLineWeights G z
  let y := θ.equivFun.symm (Cᵀ *ᵥ u)
  let H := θ.equivFun.symm h
  refine ⟨?_, ?_⟩
  · change θ.equivFun.symm (periodProduct T ((p : ℚ) • periodProduct T h (Cᵀ *ᵥ u))
      ((p : ℚ) • periodProduct T h (Cᵀ *ᵥ u))) = ((p : F) * (H*y))^2
    rw [decode_periodProduct_of_table hT, map_smul, decode_periodProduct_of_table hT]
    simp only [Algebra.smul_def, map_natCast, pow_two, H, y]
  · have ysum : y = ∑ j, u j • θ.equivFun.symm (C j) := periodLineCoordinates_eq C u
    change Algebra.trace ℚ F (H * y^2) = _
    rw [pow_two, ← mul_assoc]
    nth_rw 2 [ysum]
    rw [Finset.mul_sum, map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_smul_comm, map_smul, smul_eq_mul]
    rw [show Algebra.trace ℚ F (H*y*θ.equivFun.symm (C j)) = z j from
      periodLineWeights_eq_of_table hT h C z j nonzero]
    exact mul_comm _ _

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
theorem periodLineGram_covol_of_table (hT : IsMultiplicationTable θ T) (h : Fin n → ℚ) (C : Matrix (Fin n) (Fin n) ℚ)
    (U : HermitianLattice F (Fin 1))
    (carrier : ∀ y, y ∈ U.carrierModule ↔ ∀ i,
      y i ∈ Submodule.span ℤ (Set.range fun j => θ.equivFun.symm (C j)))
    (metric : U.metric.Over (formMatrix (θ.equivFun.symm h))) (rank : U.rank = 1) :
    ((periodLineGram T h C).det : ℝ) = (n : ℝ)^n * (U.metric.covol U.carrierModule)^2 := by
  obtain ⟨b,hb⟩ := periodLineBasis C U carrier rank
  let G := periodLineGram T h C
  have degree : finrank ℚ F = n := by simpa using Module.finrank_eq_card_basis θ
  have n0 : n ≠ 0 := degree ▸ Module.finrank_pos.ne'
  have inner (i j : Fin n) : U.metric.inner (b i) (b j) = (G i j:ℝ)/n := by
    rw [metric.inner_eq, tr, LinearMap.smul_apply, smul_eq_mul, degree]
    simp only [dotProduct, Fin.sum_univ_one, mulVec, formMatrix, hb]
    have entry : G i j = Algebra.trace ℚ F
        (θ.equivFun.symm h * θ.equivFun.symm (C i) * θ.equivFun.symm (C j)) :=
      periodLineGram_eq_of_table hT h C i j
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

theorem periodLineGram_pos_of_table (hT : IsMultiplicationTable θ T) (h : Fin n → ℚ) (C : Matrix (Fin n) (Fin n) ℚ)
    (U : HermitianLattice F (Fin 1))
    (carrier : ∀ y, y ∈ U.carrierModule ↔ ∀ i,
      y i ∈ Submodule.span ℤ (Set.range fun j => θ.equivFun.symm (C j)))
    (metric : U.metric.Over (formMatrix (θ.equivFun.symm h))) (rank : U.rank = 1) :
    (periodLineGram T h C).PosDef := by
  let G := periodLineGram T h C
  have posH (v : Place F) : 0 < v (θ.equivFun.symm h) := by
    have e := (U.metric.posDef v).diag_pos (i := 0)
    rwa [metric v] at e
  have psd : G.PosSemidef := by
    apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    · apply Matrix.ext
      intro i j
      change star (G j i) = G i j
      rw [star_trivial, (show G j i = _ from periodLineGram_eq_of_table hT h C j i),
        (show G i j = _ from periodLineGram_eq_of_table hT h C i j)]
      congr 1
      ring
    · intro u
      rw [star_trivial, (show _ = _ from periodLineGram_quad_of_table hT h C u), ← Rat.cast_nonneg (K := ℝ),
        QL.trace_eq_sum]
      exact sum_nonneg fun v _ => by rw [map_mul, map_pow]; exact mul_nonneg (posH v).le (sq_nonneg _)
  apply psd.posDef_of_det_ne_zero
  intro e
  have degree : finrank ℚ F = n := by simpa using Module.finrank_eq_card_basis θ
  have npos : 0 < n := degree ▸ Module.finrank_pos
  have vol := U.metric.covol_pos U.finitelyGenerated
  have det := periodLineGram_covol_of_table hT h C U carrier metric rank
  change (G.det : ℝ) = _ at det
  rw [e, Rat.cast_zero] at det
  have : (0 : ℝ) < (n : ℝ)^n * (U.metric.covol U.carrierModule)^2 := by positivity
  exact this.ne' det.symm

/-- The LLL seed incurs a logarithmic additive loss. This weaker bound
than the exact LLL constant will still be absorbed by a tensor power. -/
theorem periodLineScale_le_of_table (hT : IsMultiplicationTable θ T) (hp : 0 < p) (h : Fin n → ℚ) (C : Matrix (Fin n) (Fin n) ℚ)
    (U : HermitianLattice F (Fin 1))
    (carrier : ∀ y, y ∈ U.carrierModule ↔ ∀ i,
      y i ∈ Submodule.span ℤ (Set.range fun j => θ.equivFun.symm (C j)))
    (metric : U.metric.Over (formMatrix (θ.equivFun.symm h))) (rank : U.rank = 1)
    (q : ℚ) (hq : 0 < q)
    (short : q^n ≤ (2 : ℚ)^(n*n) /
      (periodLineGram T h C).det) :
    Real.log ((p : ℝ)^2 * (q : ℝ)) ≤ 2*U.deg + (n : ℝ) * Real.log 2 + 2*Real.log p := by
  let G := periodLineGram T h C
  let d := U.deg
  let vol := U.metric.covol U.carrierModule
  have dim : finrank ℚ F = n := by simpa using Module.finrank_eq_card_basis θ
  have npos : 0 < n := dim ▸ Module.finrank_pos
  have nr : (0 : ℝ) < n := by exact_mod_cast npos
  have br : (0 : ℝ) < p := by exact_mod_cast hp
  have qr : (0 : ℝ) < q := by exact_mod_cast hq
  have gn : (0 : ℝ) < G.det := by exact_mod_cast (periodLineGram_pos_of_table hT h C U carrier metric rank).det_pos
  have law : vol = intCovol F * Real.exp (-((n : ℝ)*d)) := by
    dsimp only [vol, d]
    rw [Metric.covol_eq _ U.finitelyGenerated, show moduleRank U.carrierModule = 1 from rank,
      dim, pow_one]
  have discr : (1 : ℝ) ≤ |(NumberField.discr F : ℝ)| := by
    exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero F)
  have detForm : (G.det : ℝ) =
      |(NumberField.discr F : ℝ)| * Real.exp (-((n : ℝ)*d))^2 := by
    have eq := periodLineGram_covol_of_table hT h C U carrier metric rank
    change (G.det : ℝ) = (n : ℝ)^n * vol^2 at eq
    rw [eq, law, mul_pow, intCovol, Real.sq_sqrt (by positivity), dim]
    field_simp
  have detLower : Real.exp (-((n : ℝ)*d))^2 ≤ (G.det : ℝ) := by
    rw [detForm]
    exact le_mul_of_one_le_left (by positivity) discr
  have prodBound : (q : ℝ)^n * (G.det : ℝ) ≤ (2 : ℝ)^(n*n) := by
    apply (le_div_iff₀ gn).mp
    exact_mod_cast short
  have logBound := Real.log_le_log (mul_pos (pow_pos qr _) gn) prodBound
  rw [Real.log_mul (pow_ne_zero _ qr.ne') gn.ne', Real.log_pow, Real.log_pow] at logBound
  have logDet := Real.log_le_log (pow_pos (Real.exp_pos _) _) detLower
  rw [Real.log_pow, Real.log_exp] at logDet
  have logq : Real.log (q : ℝ) ≤ 2*d + (n : ℝ) * Real.log 2 := by
    apply le_of_mul_le_mul_left (a := (n : ℝ)) _ nr
    push_cast at logBound logDet
    nlinarith only [logDet, logBound]
  rw [Real.log_mul (pow_ne_zero _ br.ne') qr.ne', Real.log_pow]
  change _ ≤ 2*d + (n : ℝ) * Real.log 2 + 2*Real.log p
  push_cast
  linarith


omit [IsTotallyReal F] in
theorem primePowerClearTraceDual
    {b a : ℕ} [Fact b.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {b^(a+1)} ℚ K] {ζ : K} {E : IntermediateField ℚ K}
    {β : Basis (Fin n) ℚ E} {A : Fin n → Finset (ZMod (b^(a+1)))}
    (hz : IsPrimitiveRoot ζ (b^(a+1))) (pres : IsPrimePowerPeriodPresentation ζ E β A)
    (missing : PrimePowerMissingFibers A) (x : E)
    (integral : ∀ y : 𝓞 E, IsIntegral ℤ (Algebra.trace ℚ E (x*y))) :
    IsIntegral ℤ (((b^(a+1) : ℕ) : E)*x) := by
  classical
  obtain ⟨B, hB⟩ := pres.2.1
  have coeff (i : Fin n) : IsIntegral ℤ (β.traceDual.repr x i) := by
    rw [Basis.traceDual_repr_apply, Algebra.traceForm_apply, ← hB]
    exact integral (B i)
  have basis (i : Fin n) : IsIntegral ℤ (((b^(a+1) : ℕ) : E) * β.traceDual i) := by
    rw [← nsmul_eq_mul]
    exact primePower_scaledTraceDual_integral hz E β A pres missing i
  rw [← β.traceDual.sum_repr x, Finset.mul_sum]
  apply IsIntegral.sum
  intro i _
  rw [Algebra.smul_def, mul_left_comm]
  exact ((coeff i).algebraMap (B := E)).mul (basis i)

/-- The arbitrary-degree LLL seed provides an integral form with a
controlled scale. Its degree-dependent additive loss is for a later
tensor-power step to absorb. -/
theorem periodLineSeed_spec_of_table {θ : Basis (Fin (n+1)) ℚ F}
    {T : Fin (n+1) → Fin (n+1) → Fin (n+1) → ℚ} (hT : IsMultiplicationTable θ T) (hp : 0 < p)
    (clear : ∀ x : F, (∀ y : 𝓞 F, IsIntegral ℤ (Algebra.trace ℚ F (x * y))) →
      IsIntegral ℤ ((p : F)*x)) (h : Fin (n+1) → ℚ)
    (C : Matrix (Fin (n+1)) (Fin (n+1)) ℚ) (U : HermitianLattice F (Fin 1))
    (carrier : ∀ y, y ∈ U.carrierModule ↔ ∀ i,
      y i ∈ Submodule.span ℤ (Set.range fun j => θ.equivFun.symm (C j)))
    (metric : U.metric.Over (formMatrix (θ.equivFun.symm h))) (rank : U.rank = 1) :
    let ans := periodLineSeed p T h C
    let φ := formMatrix (θ.equivFun.symm ans.1)
    U.IsIntegralForm φ ∧ 0 < ans.2 ∧
      (∀ v : Place F, U.IsAtMostAt v (φ.map v) ((ans.2 : ℝ) • U.metric.gram v)) ∧
      Real.log (ans.2 : ℝ) ≤ 2*U.deg + (n+1 : ℕ) * Real.log 2 + 2*Real.log p := by
  let G := periodLineGram T h C
  let z := periodLineFirst G
  let H := θ.equivFun.symm h
  let y := θ.equivFun.symm (Cᵀ *ᵥ periodLineWeights G z)
  let q := (fun i => (z i : ℚ)) ⬝ᵥ periodLineWeights G z
  let ans := periodLineSeed p T h C
  have pos : G.PosDef := periodLineGram_pos_of_table hT h C U carrier metric rank
  have nz := pos.det_pos.ne'
  obtain ⟨hq,short⟩ := periodLineFirst_short G pos
  obtain ⟨form, trace⟩ := periodLineFinish_spec_of_table hT h C z nz
  have form : θ.equivFun.symm ans.1 = ((p : F) * (H*y))^2 := form
  have trace : Algebra.trace ℚ F (H*y^2) = q := trace
  have scl : ans.2 = (p : ℚ)^2*q := rfl
  have qpos : (0 : ℚ) < q := hq
  have ymin : y ≠ 0 := by
    intro eq
    rw [eq, zero_pow (by decide), mul_zero, map_zero] at trace
    exact qpos.ne trace
  have pp : (0 : ℝ) < p := by exact_mod_cast hp
  have Hpos (v : Place F) : 0 < v H := by
    have e := (U.metric.posDef v).diag_pos (i := 0)
    rwa [metric v] at e
  have val (v : Place F) : v (θ.equivFun.symm ans.1) = ((p : ℝ)*(v H*v y))^2 := by
    rw [form, map_pow, map_mul, map_natCast, map_mul]
  have point (v : Place F) : v H*(v y)^2 ≤ (q : ℝ) := by
    rw [← trace, QL.trace_eq_sum, ← map_pow, ← map_mul]
    apply single_le_sum (s := univ) (f := fun w : Place F => w (H*y^2)) _ (mem_univ v)
    intro w _
    rw [map_mul, map_pow]
    exact mul_nonneg (Hpos w).le (sq_nonneg _)
  let a := H*y
  have traceInt (t : Fin 1 → F) (ht : t ∈ U.carrierModule) :
      IsIntegral ℤ (Algebra.trace ℚ F (a * t 0)) := by
    have mem := (carrier t).mp ht 0
    generalize eq : t 0 = s at mem ⊢
    clear eq
    induction mem using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨i,rfl⟩ := hv
      exact (periodLineWeights_eq_of_table hT h C z i nz) ▸ isIntegral_intCast _
    | zero => simpa only [mul_zero, map_zero] using (isIntegral_zero : IsIntegral ℤ (0 : ℚ))
    | add b c _ _ hb hc => simpa only [mul_add, map_add] using hb.add hc
    | smul k b _ hb =>
      rw [mul_smul_comm, map_zsmul, zsmul_eq_mul]
      exact ((isIntegral_intCast k : IsIntegral ℤ (k : ℚ)).mul hb)
  have integral (t : Fin 1 → F) (ht : t ∈ U.carrierModule) : IsIntegral ℤ ((p : F)*(a*t 0)) := by
    apply clear
    intro u
    have mem := U.carrierModule.smul_mem u ht
    convert traceInt _ mem using 2
    change (a*t 0)*(u : F) = a*((u : F)*t 0)
    ring
  change U.IsIntegralForm (formMatrix (θ.equivFun.symm ans.1)) ∧ 0 < ans.2 ∧ _ ∧ _
  refine ⟨⟨rfl, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro t ht u hu
    simp only [formMatrix, dotProduct, mulVec, Fin.sum_univ_one, form]
    have product := (integral t ht).mul (integral u hu)
    convert product using 1
    dsimp only [a]
    ring
  · intro v t _ tne
    have nz : t 0 ≠ 0 := fun e => tne (funext fun i => Subsingleton.elim i 0 ▸ e)
    have yn : v y ≠ 0 := (map_ne_zero v).mpr ymin
    simp only [formMatrix, Matrix.map_apply, dotProduct, mulVec, Fin.sum_univ_one, val]
    nlinarith [mul_pos (sq_pos_of_ne_zero nz) (sq_pos_of_ne_zero (mul_ne_zero pp.ne' (mul_ne_zero (Hpos v).ne' yn)))]
  · rw [scl]
    exact mul_pos (by positivity [hp]) qpos
  · intro v t _
    simp only [formMatrix, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, dotProduct, mulVec,
      Fin.sum_univ_one, metric v]
    change t 0 * (v (θ.equivFun.symm ans.1) * t 0) ≤ t 0 * (((ans.2 : ℝ) * v H) * t 0)
    rw [val, scl, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast]
    nlinarith only [mul_le_mul_of_nonneg_left (point v)
      (show 0 ≤ (t 0)^2*(p:ℝ)^2*v H by exact mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (Hpos v).le)]
  · have big : q^(n+1) ≤ (2 : ℚ)^((n+1)*(n+1)) / G.det := by
      refine short.trans (div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num) ?_) pos.det_pos.le)
      exact (Nat.div_le_self ..).trans (Nat.mul_le_mul_left _ (Nat.le_succ _))
    rw [scl, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast]
    exact periodLineScale_le_of_table hT hp h C U carrier metric rank q qpos big

end PrimeFiltration
