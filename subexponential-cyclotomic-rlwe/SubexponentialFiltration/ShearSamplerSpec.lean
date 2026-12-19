import SubexponentialFiltration.WrittenShear

namespace SubexponentialFiltration

open QL QL.P01 QL.Descent Matrix NumberField Module PrimeFiltration OneField
open scoped ENNReal MatrixOrder

section Prepared

variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
  {ι : Type} [Fintype ι] [DecidableEq ι] {M : HermitianLattice F ι}
  {q G : Matrix ι ι F} {χ : ι → F}

/-- Integrality and relative trace for the actual Gaussian sampler. The
exceptional correction coefficient can be chosen independently of the aspect
ratio and cutoff. -/
theorem shearSampler_covariance {d : ℕ} (hd : 0 < d)
    {c : ℚ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) (gPos : TotPos G) (nz : χ ≠ 0)
    (int : M.HasIntegralValues q) (mem : χ ∈ dualModule M.carrierModule)
    (pos : TotPos (q + (c : F) • sqf χ))
    (trace : ∑ v : Place F,
      (((primePowerShearBase d G).map v)⁻¹ * (q + (c : F) • sqf χ).map v).trace ≤
        1/(128 * (d : ℝ)))
    (axisBound : ∀ v : Place F,
      axisVal ((primePowerShearBase d G).map v) (atPlace v χ) ≤
        (primePowerShearVariance d (finrank ℚ F) : ℝ)) :
    M.HasIntegralValues (q + sqf χ) ∧ TotPos (q + sqf χ) ∧ TotPos (primePowerShearWidth d G χ) ∧
      ∑ v : Place F, (((primePowerShearWidth d G χ).map v)⁻¹ * (q + sqf χ).map v).trace ≤
        1/(2^6*(d : ℝ)) := by
  let ν := primePowerShearVariance d (finrank ℚ F)
  let P := primePowerShearBase d G
  let K₀ := q + (c : F) • sqf χ
  let H := q + sqf χ
  let W := primePowerShearWidth d G χ
  have hN : 0 < finrank ℚ F := finrank_pos
  have hν : (0 : ℝ) < ν := by dsimp [ν, primePowerShearVariance]; positivity
  have pPos (v : Place F) : (P.map v).PosDef := by
    rw [primePowerShearBase_map]
    exact (gPos v).smul (by positivity)
  have hχ (v : Place F) : atPlace v χ ≠ 0 := mt (atPlace_eq_zero v).1 nz
  have compare (v : Place F) :
      K₀.map v ≤ H.map v ∧ H.map v ≤ K₀.map v + (1 : ℝ) • sqf (atPlace v χ) := by
    simp only [K₀, H, Matrix.map_add _ (map_add v), QL.map_ratCast_smul, map_sqf, one_smul]
    let A := sqf (atPlace v χ)
    have hA : 0 ≤ A := (posSemidef_sqf (atPlace v χ)).nonneg
    have clo : (0 : ℝ) ≤ c := Rat.cast_nonneg.mpr hc₀
    have chi : (c : ℝ) ≤ 1 := by exact_mod_cast hc₁
    refine ⟨add_le_add_right (by simpa only [one_smul] using
      smul_le_smul_of_nonneg_right chi hA) _, ?_⟩
    rw [add_assoc]
    exact add_le_add_right (le_add_of_nonneg_left (smul_nonneg clo hA)) _
  have width (v : Place F) : (W.map v).PosDef := by
    rw [primePowerShearWidth_map]
    exact stretch_posDef (pPos v) (hχ v) hν
  have localTrace (v : Place F) :
      ((W.map v)⁻¹ * H.map v).trace ≤ ((P.map v)⁻¹ * K₀.map v).trace + 1/(ν : ℝ) := by
    rw [primePowerShearWidth_map]
    exact trace_stretch_inv_mul_le (pPos v) (hχ v) hν (le_stretch (axisBound v))
      (pos v).posSemidef (compare v).2
  refine ⟨?_, fun v => (pos v).of_le (compare v).1, width, ?_⟩
  · intro a ha b hb
    rw [add_mulVec, dotProduct_add, bil_sqf]
    exact (int a ha b hb).add ((mem_dualModule.1 mem a ha).mul (mem_dualModule.1 mem b hb))
  have hreal : (0 : ℝ) < d := by exact_mod_cast hd
  change ∑ v : Place F, ((W.map v)⁻¹ * H.map v).trace ≤ _
  calc
    _ ≤ ∑ v : Place F, (((P.map v)⁻¹ * K₀.map v).trace + 1/(ν : ℝ)) :=
      Finset.sum_le_sum fun v _ => localTrace v
    _ = (∑ v : Place F, ((P.map v)⁻¹ * K₀.map v).trace) + (finrank ℚ F : ℝ) / ν := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, card_place,
        nsmul_eq_mul, mul_one_div]
    _ ≤ 1/(128*(d : ℝ)) + (finrank ℚ F : ℝ)/ν := add_le_add_left trace _
    _ ≤ _ := by
      dsimp [ν, primePowerShearVariance]
      push_cast
      have hNR : (0 : ℝ) < finrank ℚ F := by exact_mod_cast hN
      field_simp
      nlinarith [mul_pos hreal hNR]

end Prepared

section IntegralDraw

variable {m n r D : ℕ} [NeZero m] {K : Type} [Field K] [NumberField K]
  [IsCyclotomicExtension {m} ℚ K] {ζ : K}
  {F : IntermediateField ℚ K} [IsTotallyReal F] {θ : Basis (Fin n) ℚ F}
  {T : Fin n → Fin n → Fin n → ℚ}
  {M : HermitianLattice F (Fin r)} [M.Full]

/-- A checked sampling basis and a prepared quadric give a valid written
Gaussian query and its exact decoded law. -/
theorem independentShearSampler_spec
    (root : IsPrimitiveRoot ζ m) (hT : IsMultiplicationTable θ T)
    (one : Fin n → ℚ) (hOne : θ.equivFun.symm one = 1)
    (Z : Fin D → Fin r → Fin n → ℚ)
    (he : IsZBasis (sharpMod M.carrierModule) (fun j i => θ.equivFun.symm (Z j i)))
    (q G : WrittenCovariance (n := n) (r := r)) (χ : Fin r → Fin n → ℚ)
    {c : ℚ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) :
    let d := n * m^2
    let q₀ := q.map θ.equivFun.symm
    let G₀ := G.map θ.equivFun.symm
    let chi := fun i => θ.equivFun.symm (χ i)
    let K₀ := q₀ + (c : F) • sqf chi
    let P := primePowerShearBase d G₀
    let J := independentShearSampler m T one Z q G χ
    TotPos G₀ → chi ≠ 0 → M.HasIntegralValues q₀ → chi ∈ dualModule M.carrierModule →
    TotPos K₀ →
    (∑ v : Place F, (((P.map v)⁻¹ * K₀.map v).trace) ≤ 1 / (128 * (d : ℝ))) →
    (∀ v : Place F, axisVal (P.map v) (atPlace v chi) ≤
      (primePowerShearVariance d (finrank ℚ F) : ℝ)) →
    J.Valid ∧ J = primePowerInstOn d (fun j i => θ.equivFun.symm (Z j i))
      (q₀ + sqf chi) (primePowerShearWidth d G₀ chi) 0 true := by
  intro d q₀ G₀ chi K₀ P J hg nz hq hchi pos tr axis
  have dim : finrank ℚ F = n := by simpa using finrank_eq_card_basis θ
  have hn : 0 < n := dim ▸ finrank_pos
  have hd : 0 < d := Nat.mul_pos hn (pow_pos (NeZero.pos m) 2)
  obtain ⟨integral, hp, ws, bound⟩ := shearSampler_covariance (M := M) hd hc₀ hc₁ hg nz hq hchi pos tr axis
  let v : Place F := Classical.choice inferInstance
  obtain ⟨hForm, hWidth, _⟩ := tableWrittenShear_eq hT hd one hOne q G χ v (hg v) nz
  have eq : J = primePowerInstOn d (fun j i => θ.equivFun.symm (Z j i))
      (q₀ + sqf chi) (primePowerShearWidth d G₀ chi) 0 true := by
    dsimp only [J, independentShearSampler]
    rw [primePowerLatticeSampler_eq hT, hForm, hWidth]
    simp only [Pi.zero_apply, map_zero]
    rfl
  refine ⟨?_, eq⟩
  have vJ := valid_tableInstOn (NeZero.pos m)
    (fun _ hx => cyclotomic_smul_mem_of_mem_sharpMod root F hx)
    finrank_pos (degree_mul_normalizedTrace_integral F) integral hp ws
    (by rwa [dim]) he 0 true
  rw [eq]
  simpa only [dim] using vJ.1

omit [IsCyclotomicExtension {m} ℚ K] in
/-- For each integer output of the sampler, decode the translation, the
unchanged transverse functional and both metric comparisons. -/
theorem independentShearOutput_spec
    (hT : IsMultiplicationTable θ T)
    (one : Fin n → ℚ) (hOne : θ.equivFun.symm one = 1)
    (B : Basis (Fin n) ℤ (𝓞 F)) (hB : ∀ i, (B i : F) = θ i)
    (short : ∀ v : Place F, ∑ j, |v (θ j)| ≤ ((n*m : ℕ) : ℝ))
    (Z : Fin D → Fin r → Fin n → ℚ)
    (q G : WrittenCovariance (n := n) (r := r)) (χ : Fin r → Fin n → ℚ)
    {R : ℕ} (hR : 0 < R) (y : Fin D → ℤ) :
    let chi := fun i => θ.equivFun.symm (χ i)
    let G₀ := G.map θ.equivFun.symm
    let P := primePowerShearBase (n*m^2) G₀
    let ξ := ofCoordsOn (fun j i => θ.equivFun.symm (Z j i)) y
    let out := independentShearOutput m (R : ℚ) T one Z q G χ y
    let ξ' := fun i => θ.equivFun.symm (out.1 i)
    let t := ξ' ⬝ᵥ axis P chi
    let rounded := θ.equivFun.symm out.2.2
    TotPos G₀ → chi ≠ 0 →
    (∃ a : F, IsIntegral ℤ a ∧ ξ' = ξ - a • chi ∧ ξ ⬝ᵥ axis P chi = t + a) ∧
    (fun i => θ.equivFun.symm (out.2.1 i)) = circ P chi ξ ∧
    circ P chi ξ' = circ P chi ξ ∧
    TotLe (((2/3 : ℚ) : F) • RankTwo.gram (R : ℚ) t) (RankTwo.gram (R : ℚ) rounded) ∧
    TotLe (RankTwo.gram (R : ℚ) rounded) (((3/2 : ℚ) : F) • RankTwo.gram (R : ℚ) t) := by
  intro chi G₀ P ξ out ξ' t rounded hg nz
  have dim : finrank ℚ F = n := by simpa using finrank_eq_card_basis θ
  have hn : 0 < n := dim ▸ finrank_pos
  have hd : 0 < n*m^2 := Nat.mul_pos hn (pow_pos (NeZero.pos m) 2)
  let v : Place F := Classical.choice inferInstance
  have pp : (P.map v).PosDef := by
    rw [primePowerShearBase_map]
    exact (hg v).smul (by have := finrank_pos (R := ℚ) (M := F); positivity)
  let u := (tableWrittenShear (n*m^2) T one q G χ).2.2
  let z := tableLatticeAnswer T Z y
  have u_eq : (fun i => θ.equivFun.symm (u i)) = axis P chi :=
    (tableWrittenShear_eq hT hd one hOne q G χ v (hg v) nz).2.2
  have z_eq : (fun i => θ.equivFun.symm (z i)) = ξ := tableLatticeAnswer_eq hT Z y
  let : NeZero (n*m) := ⟨(Nat.mul_pos hn (NeZero.pos m)).ne'⟩
  have spec := tableImprovementReduction_spec hT short B hB pp χ u z nz u_eq hR
  dsimp only at spec
  rw [z_eq] at spec
  obtain ⟨⟨a, ha, he⟩, proj, same, lo, hi⟩ := spec
  change ξ' = ξ - a • chi at he
  have shift : ξ ⬝ᵥ axis P chi = t + a := by
    dsimp only [t]
    rw [he, sub_dotProduct, smul_dotProduct, periodAxisDot v pp nz, smul_eq_mul,
      mul_one, sub_add_cancel]
  exact ⟨⟨a, ha, he, shift⟩, proj, same, lo, hi⟩

end IntegralDraw

end SubexponentialFiltration
