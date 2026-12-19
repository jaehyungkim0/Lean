import SubexponentialFiltration.ShearSamplerSpec

namespace SubexponentialFiltration

open QL QL.P01 QL.Descent Matrix NumberField Module PrimeFiltration OneField
open scoped ENNReal MatrixOrder

variable {m n r D : ℕ} [NeZero m] {K : Type} [Field K] [NumberField K]
  [IsCyclotomicExtension {m} ℚ K] {ζ : K}
  {F : IntermediateField ℚ K} [IsTotallyReal F] {θ : Basis (Fin n) ℚ F}
  {T : Fin n → Fin n → Fin n → ℚ}
  {M : HermitianLattice F (Fin r)} [M.Full]

/-- Charge total variation once for the union of bad-plane outcomes and
any additional rare event specified on the same written sample. -/
theorem independentShearDraw_joint
    (root : IsPrimitiveRoot ζ m) (hT : IsMultiplicationTable θ T)
    (one : Fin n → ℚ) (hOne : θ.equivFun.symm one = 1)
    (B : Basis (Fin n) ℤ (𝓞 F)) (hB : ∀ i, (B i : F) = θ i)
    (short : ∀ v : Place F, ∑ j, |v (θ j)| ≤ ((n*m : ℕ) : ℝ))
    (Z : Fin D → Fin r → Fin n → ℚ)
    (he : IsZBasis (sharpMod M.carrierModule) (fun j i => θ.equivFun.symm (Z j i)))
    (q G : WrittenCovariance (n := n) (r := r)) (χ : Fin r → Fin n → ℚ)
    {R : ℕ} (hR : 1 < R) {X : ℚ}
    (aspect : IsPow2 (R : ℚ)) (cutoff : IsPow2 X) (Xone : 1 ≤ X)
    (hX : 4096 * (finrank ℚ F : ℝ) * m ≤ (X : ℝ))
    {c : ℚ} (hc : 0 < c) (hc₁ : c ≤ 1) :
    let d := n * m^2
    let q₀ := q.map θ.equivFun.symm
    let G₀ := G.map θ.equivFun.symm
    let chi := fun i => θ.equivFun.symm (χ i)
    let K₀ := q₀ + (c : F) • sqf chi
    let P := primePowerShearBase d G₀
    TotPos G₀ → chi ≠ 0 → M.HasIntegralValues q₀ →
    chi ∈ dualModule M.carrierModule → ∀ (pos : TotPos K₀),
    (∀ L : M.Saturated, moduleRank L.1 = 1 → (Metric.ofE _ pos).degree L.1 ≤ 0) →
    (∑ v : Place F, (((P.map v)⁻¹ * K₀.map v).trace) ≤ 1 / (128 * (d : ℝ))) →
    (∀ v : Place F, axisVal (P.map v) (atPlace v chi) +
        (primePowerShearVariance d (finrank ℚ F) : ℝ) * (c : ℝ) / 2 ≤
      1 / (finrank ℚ F * (R : ℝ)^2)) →
    ∀ (extra : WrittenImprovementSample n r → Prop) (ε : ℝ),
    let J := independentShearSampler m T one Z q G χ
    let output := independentShearOutput m (R : ℚ) T one Z q G χ
    J.law.prob {y | extra (output y)} ≤ ε →
    let trial := independentShearDraw m (R : ℚ) T one Z q G χ
    trial.prob gauss (fun out => extra out ∨
      ∃ L, (decodeShear θ ((R : ℚ), out.2.2, X) ⟨aspect,cutoff,Xone⟩).IsLine L) ≤
      ENNReal.ofReal (ε + 3/16) := by
  intro d q₀ G₀ chi K₀ P gPos nz int mem pos noLine trace width extra ε J output extraBound trial
  have dim : finrank ℚ F = n := by simpa using finrank_eq_card_basis θ
  have hn : 0 < n := dim ▸ finrank_pos
  have hd : 0 < d := Nat.mul_pos hn (pow_pos (NeZero.pos m) 2)
  let v₁ := primePowerShearVariance d (finrank ℚ F)
  have hv₁ : (1 : ℝ) ≤ v₁ := by
    have h : 0 < v₁ := Nat.mul_pos (Nat.mul_pos (by decide) hd) finrank_pos
    exact_mod_cast Nat.succ_le_iff.2 h
  have haxis (v : Place F) :
      axisVal (P.map v) (atPlace v chi) ≤ (v₁ : ℝ) := by
    have hfirst := (le_add_of_nonneg_right (show 0 ≤ (v₁ : ℝ) * (c : ℝ) / 2 by
      exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Rat.cast_nonneg.mpr hc.le)) (by norm_num))).trans (width v)
    have hN : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Nat.succ_le_of_lt (finrank_pos (R := ℚ) (M := F))
    have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR.le
    have hden : (1 : ℝ) ≤ (finrank ℚ F : ℝ) * (R : ℝ)^2 :=
      one_le_mul_of_one_le_of_one_le hN (one_le_pow₀ hR')
    exact hfirst.trans (((div_le_one (zero_lt_one.trans_le hden)).2 hden).trans hv₁)
  obtain ⟨valid, Jeq⟩ := independentShearSampler_spec root hT one hOne Z he q G χ hc.le hc₁
    gPos nz int mem pos trace haxis
  change J.Valid at valid
  change J = _ at Jeq
  obtain ⟨_, _, wPos, _⟩ := shearSampler_covariance (M := M) hd hc.le hc₁
    gPos nz int mem pos trace haxis
  let e (j : Fin D) (i : Fin r) := θ.equivFun.symm (Z j i)
  let seed : RankTwo.Query F := decodeShear θ ((R : ℚ), (0 : Fin n → ℚ), X) ⟨aspect,cutoff,Xone⟩
  let rawQuery (ξ : Fin r → F) : RankTwo.Query F := {seed with t := ξ ⬝ᵥ axis P chi}
  let rawBad : Set (Fin r → F) := {ξ | ∃ L : (rawQuery ξ).lat.Saturated,
    moduleRank L.1 = 1 ∧ seed.kappa - Real.log (3/2)/2 ≤ (rawQuery ξ).lat.metric.degree L.1}
  let bad (out : WrittenImprovementSample n r) :=
    ∃ L, (decodeShear θ ((R : ℚ), out.2.2, X) ⟨aspect,cutoff,Xone⟩).IsLine L
  have basePos (v : Place F) : (P.map v).PosDef := by
    rw [primePowerShearBase_map]
    exact (gPos v).smul (by have := finrank_pos (R := ℚ) (M := F); positivity)
  have rare : J.law.prob {y | ofCoordsOn e y ∈ rawBad} ≤ 1/16 := by
    let I := primePowerInstOn d e (q₀+sqf chi) (primePowerShearWidth d G₀ chi) 0 true
    have lawEq : J.law = I.law := by
      let fixed (S : QL.SamplingInstance) (ds : S.D = D) : PMF (Fin D → ℤ) :=
        cast (congrArg (fun j => PMF (Fin j → ℤ)) ds) S.law
      have h {S S' : QL.SamplingInstance} (ds : S.D = D) (ds' : S'.D = D)
          (eq : S = S') : fixed S ds = fixed S' ds' := by subst S'; rfl
      exact h rfl rfl Jeq
    rw [lawEq]
    refine (primePowerInstOn_law (M := M) he d (q₀+sqf chi) wPos 0 true rawBad).trans_le ?_
    have cz : (fun v : Place F => atPlace v (0 : Fin r → F)) = 0 := by
      funext v
      exact map_zero (atPlace v)
    rw [cz]
    have hw : Metric.ofE (primePowerShearWidth d G₀ chi) wPos =
        periodStretchMetric basePos nz (fun _ => Real.sqrt_pos.2 (zero_lt_one.trans_le hv₁)) := by
      apply Metric.ext
      funext v
      simp only [Metric.ofE, Metric.ofReal, periodStretchMetric]
      rw [primePowerShearWidth_map, Real.sq_sqrt (zero_le_one.trans hv₁)]
    rw [hw]
    have hs : 1 ≤ √(v₁ : ℝ) := (Real.le_sqrt (by norm_num) (zero_le_one.trans hv₁)).2 (by simpa using hv₁)
    have widths (v : Place F) :
        axisVal (P.map v) (atPlace v chi) +
          (primePowerShearVariance (finrank ℚ F*m^2) (finrank ℚ F) : ℝ)*(c : ℝ)/2 ≤
          1/(finrank ℚ F*(seed.r : ℝ)^2) := by
      change _ ≤ 1/(finrank ℚ F*(R : ℝ)^2)
      simpa only [dim] using width v
    have tr : ∑ v : Place F, (((P.map v)⁻¹ * K₀.map v).trace) ≤
        1/(128*((finrank ℚ F*m^2 : ℕ) : ℝ)) := by rw [dim]; exact trace
    exact smallVariancePlaneCount (M := M) F root basePos nz mem hc pos noLine tr hs seed
      (by change (1 : ℚ) < R; exact_mod_cast hR) hX widths
  have transfer (y : Fin D → ℤ) (hy : bad (output y)) : ofCoordsOn e y ∈ rawBad := by
    obtain ⟨⟨a, ha, _, shift⟩, _, _, near, _⟩ :=
      independentShearOutput_spec hT one hOne B hB short Z q G χ (zero_lt_one.trans hR) y gPos nz
    obtain ⟨L, hL⟩ := hy
    let Q := decodeShear θ ((R : ℚ), (output y).2.2, X) ⟨aspect,cutoff,Xone⟩
    have h' := periodRoundedLine_hasOriginalLine Q ha shift near hL
    exact h'
  have fail : J.law.prob {y | bad (output y)} ≤ 1/16 := (PMF.pr_mono _ transfer).trans rare
  let combined out := extra out ∨ bad out
  have fails : J.law.prob {y | combined (output y)} ≤ ε + 1/16 := by
    exact (PMF.pr_union_le _ _ _).trans (add_le_add extraBound fail)
  change ((sample J).bind fun y => Alg.step [] (output y)).prob gauss combined ≤ _
  have hbind := Alg.prob_bind_step (t := sample J) (L := gauss) (line := [])
    (R := combined) (fun y : Fin J.D → ℤ => output y)
  rw [hbind]
  refine Alg.prob_ask_le (L := gauss) (q := Sum.inl J) (r := ε + 3/16)
    (P := fun y => combined (output y)) fun μ hμ => ?_
  have close : J.Close μ := hμ.1 valid
  change μ.totalVariation J.law ≤ (J.eps : ℝ) at close
  have eps : (J.eps : ℝ) = 1/8 := by norm_num [J, independentShearSampler,
      primePowerLatticeSampler, QL.SamplingInstance.eps]
  rw [eps] at close
  exact (PMF.pr_le_add_tv μ J.law _).trans ((add_le_add fails close).trans_eq (by ring))

/-- A rounded shear has no line above the independently chosen cutoff with
probability at least thirteen sixteenths for the actual written oracle draw.
The hypotheses are the prepared quadric, its sharp lattice basis and its
low-variance estimate. -/
theorem independentShearDraw_noLine
    (root : IsPrimitiveRoot ζ m) (hT : IsMultiplicationTable θ T)
    (one : Fin n → ℚ) (hOne : θ.equivFun.symm one = 1)
    (B : Basis (Fin n) ℤ (𝓞 F)) (hB : ∀ i, (B i : F) = θ i)
    (short : ∀ v : Place F, ∑ j, |v (θ j)| ≤ ((n*m : ℕ) : ℝ))
    (Z : Fin D → Fin r → Fin n → ℚ)
    (he : IsZBasis (sharpMod M.carrierModule) (fun j i => θ.equivFun.symm (Z j i)))
    (q G : WrittenCovariance (n := n) (r := r)) (χ : Fin r → Fin n → ℚ)
    {R : ℕ} (hR : 1 < R) {X : ℚ}
    (aspect : IsPow2 (R : ℚ)) (cutoff : IsPow2 X) (Xone : 1 ≤ X)
    (hX : 4096 * (finrank ℚ F : ℝ) * m ≤ (X : ℝ))
    {c : ℚ} (hc : 0 < c) (hc₁ : c ≤ 1) :
    let d := n * m^2
    let q₀ := q.map θ.equivFun.symm
    let G₀ := G.map θ.equivFun.symm
    let chi := fun i => θ.equivFun.symm (χ i)
    let K₀ := q₀ + (c : F) • sqf chi
    let P := primePowerShearBase d G₀
    TotPos G₀ → chi ≠ 0 → M.HasIntegralValues q₀ →
    chi ∈ dualModule M.carrierModule → ∀ (pos : TotPos K₀),
    (∀ L : M.Saturated, moduleRank L.1 = 1 → (Metric.ofE _ pos).degree L.1 ≤ 0) →
    (∑ v : Place F, (((P.map v)⁻¹ * K₀.map v).trace) ≤ 1 / (128 * (d : ℝ))) →
    (∀ v : Place F, axisVal (P.map v) (atPlace v chi) +
        (primePowerShearVariance d (finrank ℚ F) : ℝ) * (c : ℝ) / 2 ≤
      1 / (finrank ℚ F * (R : ℝ)^2)) →
    let trial := independentShearDraw m (R : ℚ) T one Z q G χ
    trial.prob gauss (fun out =>
      ∃ L, (decodeShear θ ((R : ℚ), out.2.2, X) ⟨aspect,cutoff,Xone⟩).IsLine L) ≤ 3/16 := by
  intro d q₀ G₀ chi K₀ P gPos nz int mem pos noLine trace width trial
  have h := independentShearDraw_joint (M := M) root hT one hOne B hB short Z he q G χ hR
    aspect cutoff Xone hX hc hc₁ gPos nz int mem pos noLine trace width (fun _ => False) 0 (by simp)
  simpa [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 16)] using h

end SubexponentialFiltration
