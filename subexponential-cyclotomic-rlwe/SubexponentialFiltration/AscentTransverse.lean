import SubexponentialFiltration.TransverseTail
import SubexponentialFiltration.ShearReindex
import PrimeFiltration.SmoothTotientImprovementDrawSpec

namespace SubexponentialFiltration

open QL QL.P01 QL.Shape QL.Square QL.Descent Matrix Module NumberField PrimeFiltration OneField
open scoped MatrixOrder

variable {m n r u δ g j D : ℕ} [NeZero m] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {m} ℚ K] {ζ : K} {F : IntermediateField ℚ K} [IsTotallyReal F]
    {θ : Basis (Fin n) ℚ F} {T : Fin n → Fin n → Fin n → ℚ}
    [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]

set_option maxHeartbeats 1800000 in
/-- A deterministic acceptance test for the written transverse functional.
Its norm conclusion holds without any distributional assumption. -/
theorem ascentTransverseAccept_spec (hT : IsMultiplicationTable θ T)
    (one : Fin n → ℚ) (hOne : θ.equivFun.symm one = 1)
    (x : WrittenLattice n δ) (U : LatData F (Fin δ)) (hx : IsEncodingOf θ x U.lat)
    (v₀ : Place F) (hg : g ∈ Set.Ioo 0 δ) (hj : 2 ≤ j)
    (e : Fin r ≃ SST ((2*j) • ω δ g)) (f : Fin u ≃ SST (j • ω δ g))
    (ρ : ℚ) (η : Fin r → Fin n → ℚ)
    (pass : periodRoundingAccept T (rationalTableauFlagLift e f)
      (ρ • tableWrittenWeylMetric T one x.2 (j • ω δ g) f) 0 η) :
    ∀ v, supFun ((reindexNLat (calculus U hg j).L e).P v) (atPlace v (fun i => θ.equivFun.symm (η i))) ≤ ρ := by
  let C := calculus U hg j
  let read := fun i => θ.equivFun.symm (η (e.symm i))
  have h : AbsLe (C.lift₀ read) ((ρ : F) • C.L'.T) :=
    (smoothImprovementDrawTest_iff hT one hOne x U hx v₀ hg e f ρ η).1 pass
  have hSup := (valid_calculus U hg j hj).supFun_le h
  intro v
  change supFun ((fun z => z ∘ e) '' C.L.P v) (atPlace v (fun i => θ.equivFun.symm (η i))) ≤ ρ
  have eq : atPlace v (fun i => θ.equivFun.symm (η i)) = (atPlace v read) ∘ e := by
    funext i
    simp [read]
  rw [eq]
  apply supFun_le ((supFun_nonneg ..).trans (hSup v))
  rintro _ ⟨z,hz,rfl⟩
  have dot : complexValue ((atPlace v read) ∘ e) (z ∘ e) = complexValue (atPlace v read) z := by
    change (∑ i : Fin r, ((atPlace v read) (e i) : ℂ) * z (e i)) = _
    exact e.sum_comp (fun i => ((atPlace v read) i : ℂ) * z i)
  rw [dot]
  exact (le_supFun (C.L.compact v) (atPlace v read) hz).trans (hSup v)

set_option maxHeartbeats 1800000 in
/-- The ideal Gaussian misses the actual rational transverse test with
probability at most one sixteenth. The written cap `ρ` is independent
of the old tower parameters. -/
theorem ascentTransverseIdeal_reject (root : IsPrimitiveRoot ζ m)
    (hT : IsMultiplicationTable θ T) (one : Fin n → ℚ) (hOne : θ.equivFun.symm one = 1)
    (B : Basis (Fin n) ℤ (𝓞 F)) (hB : ∀ i, (B i : F) = θ i)
    (short : ∀ v : Place F, ∑ j, |v (θ j)| ≤ ((n*m : ℕ) : ℝ))
    (x : WrittenLattice n δ) (U : LatData F (Fin δ)) (hx : IsEncodingOf θ x U.lat)
    (v₀ : Place F) (hg : g ∈ Set.Ioo 0 δ) (hj : 2 ≤ j)
    (e : Fin r ≃ SST ((2*j) • ω δ g)) (f : Fin u ≃ SST (j • ω δ g))
    (Z : Fin D → Fin r → Fin n → ℚ)
    (he : IsZBasis (sharpMod (reindexNLat (calculus U hg j).L e).carrierModule)
      (fun l i => θ.equivFun.symm (Z l i)))
    (q G : WrittenCovariance (n := n) (r := r)) (χ : Fin r → Fin n → ℚ)
    {R : ℕ} (hR : 0 < R) {Θ lam I ρ : ℚ} (hI : 0 < I) (hρ : 0 < ρ)
    (quadric : PeriodQuadricResult (calculus U hg j) Θ lam I
      (fun i => θ.equivFun.symm (χ (e.symm i))) (decodeTableauForm θ e q) (decodeTableauForm θ e G))
    (axisBudget : let d := finrank ℚ F*m^2
      ((128*d*finrank ℚ F : ℕ) : ℝ) * ((Θ*lam : ℚ) : ℝ) / ((3/4 : ℝ) * I)^2 +
      (primePowerShearVariance d (finrank ℚ F) : ℝ)*((lam/I^2 : ℚ) : ℝ)/2 ≤
        1/(finrank ℚ F*((R : ℚ) : ℝ)^2))
    (hc : 0 ≤ lam/I^2) (hc₁ : lam/I^2 ≤ 1)
    (tailBudget : let C := calculus U hg j
      Real.log (80 * (finrank ℚ F : ℝ) * C.nZ) *
        (128 * ((finrank ℚ F*m^2 : ℕ) : ℝ) * (finrank ℚ F : ℝ)^2 * ((Θ*lam : ℚ) : ℝ)) ≤
        ((ρ : ℝ)/2^C.t)^2) :
    let J := independentShearSampler m T one Z q G χ
    let result := independentShearOutput m (R : ℚ) T one Z q G χ
    J.law.prob {y | ¬periodRoundingAccept T (rationalTableauFlagLift e f)
      (ρ • tableWrittenWeylMetric T one x.2 (j • ω δ g) f) 0 (result y).2.1} ≤ 1/16 := by
  classical
  intro J result
  let C := calculus U hg j
  let I₀ := fun i => θ.equivFun.symm (χ (e.symm i))
  let q₀ := decodeTableauForm θ e q
  let G₀ := decodeTableauForm θ e G
  let K₀ := q₀ + ((lam/I^2 : ℚ) : F) • sqf I₀
  let d := finrank ℚ F*m^2
  let P := primePowerShearBase d G₀
  let b₁ (l : Fin D) (i : Fin r) := θ.equivFun.symm (Z l i)
  let b (l : Fin D) := b₁ l ∘ e.symm
  let valid := valid_calculus U hg j hj
  have dim : finrank ℚ F = n := by simpa using finrank_eq_card_basis θ
  have hd : 0 < d := Nat.mul_pos finrank_pos (pow_pos (NeZero.pos m) 2)
  obtain ⟨gPos,nz,pos,trace,tr,width⟩ := independentQuadric_shearConditions valid quadric hI hd axisBudget
  have haxis (v : Place F) :
      axisVal (P.map v) (atPlace v I₀) ≤ (primePowerShearVariance d (finrank ℚ F) : ℝ) := by
    have h := (le_add_of_nonneg_right (show 0 ≤ (primePowerShearVariance d (finrank ℚ F) : ℝ) *
      ((lam/I^2 : ℚ) : ℝ)/2 by positivity)).trans (width v)
    have hN : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Nat.succ_le_of_lt (finrank_pos (R := ℚ) (M := F))
    have r1 : (1 : ℝ) ≤ (R : ℚ) := by push_cast; exact_mod_cast Nat.succ_le_of_lt hR
    have hden : (1 : ℝ) ≤ (finrank ℚ F : ℝ)*((R : ℚ) : ℝ)^2 :=
      one_le_mul_of_one_le_of_one_le hN (one_le_pow₀ r1)
    have hvar : 0 < primePowerShearVariance d (finrank ℚ F) := by
      have : 0 < finrank ℚ F := finrank_pos
      unfold primePowerShearVariance
      positivity
    exact h.trans (((div_le_one (zero_lt_one.trans_le hden)).2 hden).trans (by exact_mod_cast hvar))
  have gEq : G.map θ.equivFun.symm = G₀.submatrix e e := by
    ext i j
    simp only [G₀, decodeTableauForm, Matrix.map_apply, Matrix.submatrix_apply, e.symm_apply_apply]
  have qEq : q.map θ.equivFun.symm = q₀.submatrix e e := by
    ext i j
    simp only [q₀, decodeTableauForm, Matrix.map_apply, Matrix.submatrix_apply, e.symm_apply_apply]
  have χEq : (fun i => θ.equivFun.symm (χ i)) = I₀ ∘ e := by
    funext i
    simp [I₀]
  have pEq : primePowerShearBase (n*m^2) (G.map θ.equivFun.symm) = P.submatrix e e := by
    rw [gEq, ← dim]
    rfl
  have kEq : q.map θ.equivFun.symm + ((lam/I^2 : ℚ) : F) • sqf (fun i => θ.equivFun.symm (χ i)) =
      K₀.submatrix e e := by rw [χEq,qEq]; rfl
  have g₁ : TotPos (G.map θ.equivFun.symm) := gEq ▸ fun v => (gPos v).submatrix e.injective
  have nz₁ : (fun i => θ.equivFun.symm (χ i)) ≠ 0 := by
    rw [χEq]
    intro hn
    apply nz
    exact e.surjective.injective_comp_right hn
  have int₁ := qEq ▸ periodReindexIntegral C.L e quadric.integral
  have mem₁ := χEq ▸ dual_reindex C.L e quadric.functional
  have pos₁ : TotPos (q.map θ.equivFun.symm +
      ((lam/I^2 : ℚ) : F) • sqf (fun i => θ.equivFun.symm (χ i))) := kEq ▸ fun v => (pos v).submatrix e.injective
  have tr₁ :
      ∑ v : Place F, (((primePowerShearBase (n*m^2) (G.map θ.equivFun.symm)).map v)⁻¹ *
        (q.map θ.equivFun.symm + ((lam/I^2 : ℚ) : F) • sqf (fun i => θ.equivFun.symm (χ i))).map v).trace ≤
        1/(128*((n*m^2 : ℕ) : ℝ)) := by
    rw [pEq,kEq]
    simp_rw [periodReindexTrace]
    have deq : n*m^2 = d := congrArg (·*m^2) dim.symm
    rw [deq]
    exact tr
  have axis₁ (v : Place F) :
      axisVal ((primePowerShearBase (n*m^2) (G.map θ.equivFun.symm)).map v)
        (atPlace v (fun i => θ.equivFun.symm (χ i))) ≤ (primePowerShearVariance (n*m^2) (finrank ℚ F) : ℝ) := by
    rw [pEq,χEq]
    change axisVal ((P.map v).submatrix e e) (atPlace v I₀ ∘ e) ≤ _
    rw [periodAxisVal_reindex]
    simpa only [d, dim] using haxis v
  have instEq := (independentShearSampler_spec root hT one hOne Z he q G χ hc hc₁
    g₁ nz₁ int₁ mem₁ pos₁ tr₁ axis₁).2
  let J₀ := primePowerInstOn d b (q₀ + sqf I₀) (primePowerShearWidth d G₀ I₀) 0 true
  have JEq : J = J₀ := by
    change J = _ at instEq
    have deq : n*m^2 = d := by rw [← dim]
    rw [instEq, deq, qEq, χEq, gEq, primePowerShearWidth_reindex]
    exact primePowerInstOn_zero_unreindex e d (q₀+sqf I₀) (primePowerShearWidth d G₀ I₀) b₁ true
  have lawEq : J.law = J₀.law := by
    let fixed (Q : QL.SamplingInstance) (h : Q.D = D) : PMF (Fin D → ℤ) :=
      cast (congrArg (fun m => PMF (Fin m → ℤ)) h) Q.law
    have transport {Q S : QL.SamplingInstance} (dq : Q.D = D) (ds : S.D = D) (h : Q = S) :
        fixed Q dq = fixed S ds := by subst S; rfl
    exact transport rfl rfl JEq
  obtain ⟨net, hnet, control⟩ := valid.net.exists_points
  have hρR : (0 : ℝ) < ρ := Rat.cast_pos.mpr hρ
  have hW : (0 : ℝ) ≤ ((Θ*lam : ℚ) : ℝ) := Rat.cast_nonneg.mpr trace.s_pos.le
  have rare := independentShearTail_ideal root (periodSharpBasis_unreindex C.L e he) hc hc₁ gPos nz
    quadric.integral quadric.functional pos tr haxis net valid.one_le_nZ
    (fun v => by exact_mod_cast (hnet v).2) hW (show 0 ≤ (ρ : ℝ)/2^C.t by positivity)
    (fun v z hz => trace.herm_le ((hnet v).1 hz)) tailBudget
  rw [lawEq]
  refine (PMF.pr_mono _ ?_).trans rare
  intro y fail
  by_contra! passed
  have bound : AbsLe (C.lift₀ (circ P I₀ (ofCoordsOn b y))) ((ρ : F) • C.L'.T) := by
    apply control ((ρ : ℝ)/2^C.t) ρ _ (by positivity)
    · exact (div_mul_cancel₀ _ (by positivity)).le
    · intro v z hz
      exact le_of_not_gt (fun violation => passed ⟨v,z,hz,violation⟩)
  have proj := (independentShearOutput_spec hT one hOne B hB short Z q G χ hR y g₁ nz₁).2.1
  rw [pEq, χEq] at proj
  have yEq : ofCoordsOn b₁ y = ofCoordsOn b y ∘ e := by
    let yD : Fin D → ℤ := y
    have h := congrArg (fun t => t ∘ e) (periodOfCoordsOn_unreindex e b₁ yD)
    funext i
    simpa only [b, Function.comp_apply, e.symm_apply_apply] using congrFun h i
  change (fun i => θ.equivFun.symm ((result y).2.1 i)) =
    circ (P.submatrix e e) (I₀ ∘ e) (ofCoordsOn b₁ y) at proj
  rw [yEq, periodCirc_reindex] at proj
  have read : (fun i => θ.equivFun.symm ((result y).2.1 (e.symm i))) =
      circ P I₀ (ofCoordsOn b y) := by
    funext i
    simpa only [Function.comp_apply, e.apply_symm_apply] using congrFun proj (e.symm i)
  apply fail
  exact (smoothImprovementDrawTest_iff hT one hOne x U hx v₀ hg e f ρ (result y).2.1).2
    (read.symm ▸ bound)

end SubexponentialFiltration
