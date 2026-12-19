import PrimeFiltration.PrimePowerSampler
import PrimeFiltration.PeriodLatticeSamplerWrite
import PrimeFiltration.PrimePowerMultiplication

namespace PrimeFiltration

open QL QL.P01 QL.Descent OneField RankOne Matrix Module NumberField

/-- The polynomial sample query in the chosen period coordinates. -/
def primePowerLatticeSampler {n r D : ℕ} (scale : ℕ) (T : Fin n → Fin n → Fin n → ℚ)
    (E : Fin D → Fin r → Fin n → ℚ) (a S : Matrix (Fin r) (Fin r) (Fin n → ℚ))
    (c : Fin r → Fin n → ℚ) (eighth : Bool) : QL.SamplingInstance :=
  ⟨D, of fun j k => ((scale : ℚ) * periodLatticeTrGram T E a j k).num,
    periodLatticeTrGram T E S,
    fun j => ∑ u, periodNormalizedTrace T (periodProduct T (c u) (E j u)), eighth⟩

theorem primePowerLatticeSampler_poly {Γ : Ctx} {n r D p : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {E : ∀ i, Fin (D i) → Fin (r i) → Fin (n i) → ℚ}
    {a S : ∀ i, Matrix (Fin (r i)) (Fin (r i)) (Fin (n i) → ℚ)}
    {c : ∀ i, Fin (r i) → Fin (n i) → ℚ} {eighth : Γ.ι → Bool}
    (hn : PolyU Γ n) (hr : PolyU Γ r) (hD : PolyU Γ D) (hp : Poly Γ p) (hT : Poly Γ T)
    (hE : Poly Γ E) (ha : Poly Γ a) (hS : Poly Γ S) (hc : Poly Γ c) (heighth : Poly Γ eighth) :
    Poly Γ fun i => primePowerLatticeSampler (p i) (T i) (E i) (a i) (S i) (c i) (eighth i) := by
  let ed := PolyEnum.fin hD
  have b : Poly Γ fun i => (of fun j k => ((p i : ℚ) * periodLatticeTrGram (T i) (E i) (a i) j k).num :
      Matrix (Fin (D i)) (Fin (D i)) ℤ) := by
    apply Poly.lam ed
    apply Poly.lam ed.weaken
    exact (hp.weaken.weaken.rat_natCast.rat_mul
      (((periodLatticeTrGram_poly hn hr hD hT hE ha).weaken.weaken.app Poly.var.weaken).app Poly.var)).rat_num
  have center : Poly Γ fun i j => ∑ u, periodNormalizedTrace (T i)
      (periodProduct (T i) (c i u) (E i j u)) := by
    apply Poly.lam ed
    apply Poly.finset_sum (Poly.const (1 : ℚ)) (Poly.finset_univ (PolyEnum.fin hr).weaken)
    exact periodNormalizedTrace_poly hn.toPoly.weaken.weaken hT.weaken.weaken
      (periodProduct_poly hT.weaken.weaken (hc.weaken.weaken.app Poly.var)
        ((hE.weaken.weaken.app Poly.var.weaken).app Poly.var))
  exact Poly.samplingInstance b (periodLatticeTrGram_poly hn hr hD hT hE hS) center heighth

theorem periodNormalizedTrace_eq_of_table {n : ℕ} {F : Type} [Field F] [NumberField F]
    {θ : Basis (Fin n) ℚ F} {T : Fin n → Fin n → Fin n → ℚ}
    (hT : IsMultiplicationTable θ T) (x : Fin n → ℚ) :
    periodNormalizedTrace T x = tr (θ.equivFun.symm x) := by
  have dim : finrank ℚ F = n := by simpa using finrank_eq_card_basis θ
  rw [periodNormalizedTrace, periodRegular_eq_of_table hT, ← Algebra.trace_eq_matrix_trace θ,
    tr_apply, dim]

theorem periodLatticeTrGram_eq_of_table {n r D : ℕ} {F : Type} [Field F] [NumberField F]
    {θ : Basis (Fin n) ℚ F} {T : Fin n → Fin n → Fin n → ℚ}
    (hT : IsMultiplicationTable θ T)
    (E : Fin D → Fin r → Fin n → ℚ) (a : Matrix (Fin r) (Fin r) (Fin n → ℚ)) :
    periodLatticeTrGram T E a = trGram (a.map θ.equivFun.symm)
      (fun j u => θ.equivFun.symm (E j u)) := by
  ext j k
  simp only [periodLatticeTrGram, trGram, Matrix.of_apply, dotProduct, mulVec,
    Matrix.map_apply, Finset.mul_sum, map_sum, periodNormalizedTrace_eq_of_table hT,
    decode_periodProduct_of_table hT]

/-- The written query decodes to the rescaled semantic sampling instance. -/
theorem primePowerLatticeSampler_eq {n r D : ℕ} {F : Type} [Field F] [NumberField F]
    {θ : Basis (Fin n) ℚ F} {T : Fin n → Fin n → Fin n → ℚ}
    (hT : IsMultiplicationTable θ T) (scale : ℕ) (E : Fin D → Fin r → Fin n → ℚ)
    (a S : Matrix (Fin r) (Fin r) (Fin n → ℚ)) (c : Fin r → Fin n → ℚ) (eighth : Bool) :
    primePowerLatticeSampler scale T E a S c eighth =
      primePowerInstOn scale (fun j u => θ.equivFun.symm (E j u)) (a.map θ.equivFun.symm)
        (S.map θ.equivFun.symm) (fun u => θ.equivFun.symm (c u)) eighth := by
  dsimp only [primePowerLatticeSampler, primePowerInstOn]
  rw [periodLatticeTrGram_eq_of_table hT, periodLatticeTrGram_eq_of_table hT]
  congr 1
  funext j
  simp only [trVal, dotProduct, map_sum, periodNormalizedTrace_eq_of_table hT,
    decode_periodProduct_of_table hT]

/-- Columns of the inverse normalized trace Gram matrix are the written
trace-dual vectors. The output stores those columns as rows. -/
noncomputable def primePowerSharpRows {n : ℕ} (T : Fin n → Fin n → Fin n → ℚ) :
    Matrix (Fin n) (Fin n) ℚ :=
  ((Matrix.of fun i j => periodNormalizedTrace T (fun k => T k i j))⁻¹)ᵀ

theorem primePowerSharpRows_poly {Γ : Ctx} {n : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    (hn : PolyU Γ n) (hT : Poly Γ T) :
    Poly Γ fun i => primePowerSharpRows (T i) := by
  let en := PolyEnum.fin hn
  have gram : Poly Γ (fun i => (Matrix.of fun j k =>
      periodNormalizedTrace (T i) (fun a => T i a j k) : Matrix (Fin (n i)) (Fin (n i)) ℚ)) := by
    apply Poly.lam en
    apply Poly.lam en.weaken
    apply periodNormalizedTrace_poly hn.toPoly.weaken.weaken hT.weaken.weaken
    apply Poly.lam en.weaken.weaken
    exact ((hT.weaken.weaken.weaken.app Poly.var).app Poly.var.weaken.weaken).app Poly.var.weaken
  exact Poly.transpose en gram.matrix_inv en

theorem primePowerSharpRows_eq {n : ℕ} {F : Type} [Field F] [NumberField F]
    {θ : Basis (Fin n) ℚ F} {T : Fin n → Fin n → Fin n → ℚ}
    (hT : IsMultiplicationTable θ T) (j : Fin n) :
    θ.equivFun.symm (primePowerSharpRows T j) = (n : ℚ) • θ.traceDual j := by
  classical
  let G : Matrix (Fin n) (Fin n) ℚ := Matrix.of fun i j =>
    periodNormalizedTrace T (fun k => T k i j)
  let D := Algebra.traceMatrix ℚ θ
  have dim : finrank ℚ F = n := by simpa using finrank_eq_card_basis θ
  have nn : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (dim ▸ Module.finrank_pos.ne')
  have col (i j : Fin n) : θ.equivFun.symm (fun k => T k i j) = θ i * θ j := by
    apply θ.equivFun.injective
    rw [LinearEquiv.apply_symm_apply]
    exact funext fun k => hT k i j
  have gram : G = (n : ℚ)⁻¹ • D := by
    ext i j
    change periodNormalizedTrace T (fun k => T k i j) = _
    rw [periodNormalizedTrace_eq_of_table hT, col, tr_apply, dim, Matrix.smul_apply]
    dsimp only [D]
    rw [Algebra.traceMatrix_apply, Algebra.traceForm_apply, smul_eq_mul, div_eq_inv_mul]
  have det : IsUnit G.det := by
    rw [gram, Matrix.det_smul]
    exact ((isUnit_iff_ne_zero.mpr (inv_ne_zero nn)).pow _).mul
      (Algebra.discr_isUnit_of_basis ℚ θ)
  let z := (n : ℚ) • θ.traceDual j
  have vec : G *ᵥ θ.equivFun z = Pi.single j 1 := by
    rw [gram, Matrix.smul_mulVec, Algebra.traceMatrix_of_basis_mulVec]
    funext i
    change (n : ℚ)⁻¹ * Algebra.trace ℚ F (z * θ i) = _
    rw [show z * θ i = (n : ℚ) • (θ.traceDual j * θ i) by rw [smul_mul_assoc],
      map_smul, Basis.trace_traceDual_mul, smul_eq_mul,
      ← mul_assoc, inv_mul_cancel₀ nn, one_mul]
    by_cases eq : i = j <;> simp [eq]
  have coord : θ.equivFun z = G⁻¹ *ᵥ Pi.single j 1 := by
    rw [← vec, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ det, Matrix.one_mulVec]
  apply θ.equivFun.injective
  rw [LinearEquiv.apply_symm_apply, coord]
  funext i
  change G⁻¹ i j = _
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

/-- The written dual rows span exactly the trace-dual enlargement of
the integer ring used in sampler query preparation. -/
theorem primePowerSharpRows_span {n : ℕ} {F : Type} [Field F] [NumberField F]
    {θ : Basis (Fin n) ℚ F} {T : Fin n → Fin n → Fin n → ℚ}
    (hT : IsMultiplicationTable θ T)
    (B : Basis (Fin n) ℤ (𝓞 F)) (hB : ∀ i, (B i : F) = θ i) :
    Submodule.span ℤ (Set.range fun j => θ.equivFun.symm (primePowerSharpRows T j)) =
      (sharp F : Submodule (𝓞 F) F).restrictScalars ℤ := by
  classical
  have dim : finrank ℚ F = n := by simpa using finrank_eq_card_basis θ
  have nn : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (dim ▸ Module.finrank_pos.ne')
  let u (i : Fin n) := (n : ℚ) • θ.traceDual i
  have pair (i j : Fin n) : tr (u i * θ j) = if j = i then 1 else 0 := by
    rw [show u i * θ j = (n : ℚ) • (θ.traceDual i * θ j) from smul_mul_assoc ..,
      tr_apply, map_smul, Basis.trace_traceDual_mul, smul_eq_mul, dim]
    exact mul_div_cancel_left₀ _ nn
  have uMem (i : Fin n) : u i ∈ sharp F := by
    apply QL.mem_sharp.mpr
    intro y hy
    let v : 𝓞 F := ⟨y, hy⟩
    have expansion : ∑ j, B.repr v j • θ j = y := by
      have eq := congrArg (fun z : 𝓞 F => (z : F)) (B.sum_repr v)
      simpa only [map_sum, map_zsmul, hB, show (v : F) = y from rfl] using eq
    have int : IsIntegral ℤ (tr (u i * y)) := by
      rw [← expansion, Finset.mul_sum, map_sum]
      apply IsIntegral.sum
      intro j _
      rw [zsmul_eq_mul, mul_left_comm, ← zsmul_eq_mul, map_zsmul, pair]
      split <;> simp [isIntegral_intCast, isIntegral_zero]
    obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp int
    exact ⟨z, hz.symm⟩
  simp_rw [primePowerSharpRows_eq hT]
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro z ⟨i, rfl⟩
    exact uMem i
  · intro z hz
    change z ∈ sharp F at hz
    have expansion : ∑ i, tr (z * θ i) • u i = z := by
      simp only [u, smul_smul, tr_apply, dim, div_mul_cancel₀ _ nn,
        ← Algebra.traceForm_apply, ← Basis.traceDual_repr_apply]
      exact θ.traceDual.sum_repr z
    rw [← expansion]
    apply Submodule.sum_mem
    intro i _
    obtain ⟨c, hc⟩ := QL.mem_sharp.mp hz (θ i) (hB i ▸ (B i).2)
    rw [hc, show (c : ℚ) • u i = c • u i by simp [Algebra.smul_def]]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- Count the nonzero basis traces to recover the trace denominator
directly from the written multiplication table. -/
def primePowerWrittenTraceDenominator {n : ℕ} (T : Fin n → Fin n → Fin n → ℚ) : ℕ :=
  (Finset.univ.filter (fun i => (∑ j, T j i j) ≠ 0)).card

theorem primePowerWrittenTraceDenominator_poly {Γ : Ctx} {n : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    (hn : PolyU Γ n) (hT : Poly Γ T) :
    Poly Γ fun i => primePowerWrittenTraceDenominator (T i) := by
  let en := PolyEnum.fin hn
  classical
  let U (i : Γ.ι) : Finset (Fin (n i)) := Finset.univ
  let Δ := Γ.ext (fun i => Fin (n i)) (fun i j => j ∈ U i)
  have trace : Poly Δ (fun z => ∑ j, T z.1 j z.2.1 j) := by
    apply Poly.finset_sum (Poly.const (1 : ℚ)) (Poly.finset_univ en.weaken)
    exact ((hT.weaken.weaken.app Poly.var).app Poly.var.weaken).app Poly.var
  exact (Poly.finset_filter (s := U) (P := fun i j => (∑ k, T i k j k) ≠ 0)
    (Poly.finset_univ en) ((trace.eq (Poly.const 0)).not)).finset_card_nat

theorem primePowerWrittenTraceDenominator_eq {p a n : ℕ} [hp : Fact p.Prime]
    {F : Type} [Field F] [NumberField F] {θ : Basis (Fin n) ℚ F}
    {T : Fin n → Fin n → Fin n → ℚ} (hT : IsMultiplicationTable θ T)
    (data : PrimePowerRealTraceData p a θ) :
    primePowerWrittenTraceDenominator T =
      (Finset.univ.filter (fun i => data.label i = {0})).card := by
  classical
  have trace (i : Fin n) : (∑ j, T j i j) = Algebra.trace ℚ F (θ i) := by
    rw [Algebra.trace_eq_matrix_trace θ, Matrix.trace]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.diag_apply, Algebra.leftMulMatrix_eq_repr_mul]
    exact hT j i j
  simp only [primePowerWrittenTraceDenominator, trace, data.trace_eq]
  congr 1
  apply Finset.filter_congr
  intro i _
  have nz : (p ^ data.precedingExponent : ℚ) ≠ 0 := by positivity
  by_cases hi : data.label i = {0} <;> simp [hi, nz]

/-- A single written query uses the same scaling as the certified field
model. The degree bound for the scale depends only on the base prime. -/
theorem primePowerWrittenTraceScale_le {p a n : ℕ} [hp : Fact p.Prime]
    {F : Type} [Field F] [NumberField F] {θ : Basis (Fin n) ℚ F}
    {T : Fin n → Fin n → Fin n → ℚ} (hT : IsMultiplicationTable θ T)
    (data : PrimePowerRealTraceData p a θ) :
    primePowerWrittenTraceDenominator T * p^2 ≤ (p - 1)*p^2 := by
  rw [primePowerWrittenTraceDenominator_eq hT data]
  have tower : (finrank ℚ F : ℚ) * data.relativeDegree =
      (p ^ data.precedingExponent : ℚ) * (p - 1) := by
    have eq := congrArg (Nat.cast : ℕ → ℚ) data.degree_eq
    simpa [Nat.cast_sub hp.out.one_lt.le] using eq
  have b := (primePowerGramBlock_zero_sum θ data.label {0}
    (p ^ data.precedingExponent) p data.relativeDegree (by positivity) (by positivity)
    tower data.trace_eq data.gram_eq).1
  apply Nat.mul_le_mul_right
  have rel : data.relativeDegree * (Finset.univ.filter (fun i => data.label i = {0})).card =
      p - 1 := by
    rw [← Nat.cast_inj (R := ℚ), Nat.cast_mul, Nat.cast_sub hp.out.one_lt.le]
    exact b
  rw [← rel]
  exact Nat.le_mul_of_pos_left _ (zero_lt_two.trans_le data.relativeDegree_two_le)

/-- The written improvement query uses the scale computed from the same
period table that encodes its forms. The scale clears the integral Gram
and gives the actual relative trace bound for the widened covariance. -/
theorem primePowerWrittenShearSampler_valid {p a n D r : ℕ} [hp : Fact p.Prime]
    {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {p ^ (a + 1)} ℚ K]
    {ζ : K} (odd : p ≠ 2) (root : IsPrimitiveRoot ζ (p ^ (a + 1)))
    {F : IntermediateField ℚ K} [IsTotallyReal F] {θ : Basis (Fin n) ℚ F}
    {T : Fin n → Fin n → Fin n → ℚ} (hT : IsMultiplicationTable θ T)
    (traceData : PrimePowerRealTraceData p a θ) (basis : Basis (Fin n) ℤ (𝓞 F))
    (hB : ∀ i, (basis i : F) = θ i)
    {M : NLat F (Fin r)} [M.toHermitianLattice.Full]
    (E : Fin D → Fin r → Fin n → ℚ)
    (he : IsZBasis (sharpMod M.carrierModule) (fun j u => θ.equivFun.symm (E j u)))
    (q G : Matrix (Fin r) (Fin r) F) (χ : Fin r → F)
    (χ_ne : χ ≠ 0) (hχ : χ ∈ dualModule M.carrierModule)
    {c b : ℚ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    (integral : M.HasIntegralValues q)
    (pos : TotPos (q + (c : F) • sqf χ))
    (traceCond : M.TraceCond (fun v => (q + (c : F) • sqf χ).map v) G b)
    (a S : Matrix (Fin r) (Fin r) (Fin n → ℚ)) (center : Fin r → Fin n → ℚ)
    (eighth : Bool) :
    let t := primePowerWrittenTraceDenominator T
    let d := t*p^2
    (∀ v : Place F, axisVal ((primePowerShearBase d G).map v) (atPlace v χ) ≤
      (primePowerShearVariance d (finrank ℚ F) : ℝ)) →
    a.map θ.equivFun.symm = q + sqf χ →
    S.map θ.equivFun.symm = primePowerShearWidth d G χ →
    (primePowerLatticeSampler d T E a S center eighth).Valid := by
  intro t d axis ha hs
  have clear : 0 < t ∧ t ∣ p - 1 ∧ ∀ x : 𝓞 F, IsIntegral ℤ ((t : ℚ) * tr (x : F)) := by
    dsimp only [t]
    rw [primePowerWrittenTraceDenominator_eq hT traceData]
    exact primePowerTraceDenominator_spec traceData basis hB
  have dp : 0 < d := Nat.mul_pos clear.1 (pow_pos hp.out.pos _)
  obtain ⟨integ, phiPos, width, trace⟩ := primePowerShearWidth_valid (S := M) dp hc₀ hc₁ χ_ne
    integral hχ pos traceCond axis
  rw [primePowerLatticeSampler_eq hT, ha, hs]
  have dpR : (0 : ℝ) < d := by exact_mod_cast dp
  have bound : ∑ v : Place F,
      (((primePowerShearWidth d G χ).map v)⁻¹ * (q + sqf χ).map v).trace ≤
        1/(2^6*(d : ℝ)) := by
    exact trace.trans (by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith)
  exact (valid_primePowerInstOn odd root clear.1 clear.2.2 integ phiPos width bound he
    (fun i => θ.equivFun.symm (center i)) eighth).1

end PrimeFiltration
