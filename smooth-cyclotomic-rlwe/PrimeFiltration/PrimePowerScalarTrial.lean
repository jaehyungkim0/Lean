import PrimeFiltration.PrimePowerScalarBounds
import PrimeFiltration.PrimePowerLatticeRounding

namespace PrimeFiltration

open QL OneField Module NumberField Matrix RankOne

/-- Sample the squared line using the prime-power trace scaling. -/
def primePowerRootQuery {n : ℕ} (p : ℕ) (T : Fin n → Fin n → Fin n → ℚ)
    (E : Matrix (Fin n) (Fin n) ℚ) (h a : Fin n → ℚ) (s : ℚ) : QL.SamplingInstance :=
  let t := primePowerWrittenTraceDenominator T
  let wide := t*p
  primePowerLatticeSampler (t*p^2) T (fun j (_ : Fin 1) => E j)
    (fun _ _ => a) (fun _ _ => periodRootWidthCoeff wide T h s)
    (fun _ => periodRootCenterCoeff h (periodRootTolerance wide n s)) false

noncomputable def primePowerRootOutput {n : ℕ} (p : ℕ) (T : Fin n → Fin n → Fin n → ℚ)
    (E : Matrix (Fin n) (Fin n) ℚ) (h : Fin n → ℚ) (s : ℚ) (y : Fin n → ℤ) :
    Option ((Fin n → ℚ) × ℚ) :=
  let ρ := periodRootTolerance (primePowerWrittenTraceDenominator T*p) n s
  let χ := primePowerLatticeAnswer T (fun j (_ : Fin 1) => E j) y 0
  if periodRootAccept T h χ ρ then some ((4 : ℚ) • χ, 20*ρ) else none

variable {p a n : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p^(a+1)} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ F} {A : Fin n → Finset (ZMod (p^(a+1)))}
    {T : Fin n → Fin n → Fin n → ℚ} [IsTotallyReal F]

omit [IsTotallyReal F] [Fact p.Prime] in
/-- The written query coincides with the intrinsic conductor-scaled
sampler for the powered line. -/
theorem primePowerRootQuery_eq (hT : IsMultiplicationTable θ T) (E : Matrix (Fin n) (Fin n) ℚ) (h a : Fin n → ℚ) (s : ℚ) :
    let e (j : Fin n) (_ : Fin 1) := θ.equivFun.symm (E j)
    let H := θ.equivFun.symm h
    let S := ((periodScalarWidth (primePowerWrittenTraceDenominator T*p) n s : ℚ) : F) * H^2
    let c (_ : Fin 1) := ((4*periodRootTolerance (primePowerWrittenTraceDenominator T*p) n s : ℚ) : F) * H
    primePowerRootQuery p T E h a s =
      primePowerInstOn (primePowerWrittenTraceDenominator T*p^2) e (formMatrix (θ.equivFun.symm a)) (formMatrix S) c false := by
  dsimp only [primePowerRootQuery]
  have width : θ.equivFun.symm (periodRootWidthCoeff (primePowerWrittenTraceDenominator T*p) T h s) =
      ((periodScalarWidth (primePowerWrittenTraceDenominator T*p) n s : ℚ) : F) *
        (θ.equivFun.symm h)^2 := by
    rw [periodRootWidthCoeff, map_smul, decode_periodProduct_of_table hT, Rat.smul_def, pow_two]
  have center : θ.equivFun.symm (periodRootCenterCoeff h (periodRootTolerance (primePowerWrittenTraceDenominator T*p) n s)) =
      ((4*periodRootTolerance (primePowerWrittenTraceDenominator T*p) n s : ℚ) : F) * θ.equivFun.symm h := by
    rw [periodRootCenterCoeff, map_smul, Rat.smul_def]
  refine (primePowerLatticeSampler_eq (r := 1) hT _
    (fun j _ => E j)
    (fun _ _ => a)
    (fun _ _ => periodRootWidthCoeff (primePowerWrittenTraceDenominator T*p) T h s)
    (fun _ => periodRootCenterCoeff h (periodRootTolerance (primePowerWrittenTraceDenominator T*p) n s))
    false).trans ?_
  let A₀ : Matrix (Fin 1) (Fin 1) (Fin n → ℚ) := fun _ _ => a
  let W₀ : Matrix (Fin 1) (Fin 1) (Fin n → ℚ) := fun _ _ =>
    periodRootWidthCoeff (primePowerWrittenTraceDenominator T*p) T h s
  have A : A₀.map θ.equivFun.symm = formMatrix (θ.equivFun.symm a) := rfl
  have W : W₀.map θ.equivFun.symm =
      formMatrix (((periodScalarWidth (primePowerWrittenTraceDenominator T*p) n s : ℚ) : F) *
        (θ.equivFun.symm h)^2) := Matrix.ext fun _ _ => width
  change primePowerInstOn _ _ (A₀.map θ.equivFun.symm) (W₀.map θ.equivFun.symm) _ false = _
  rw [A, W, center]

omit [Fact p.Prime] in
/-- Every accepted written answer is a positive integral form on the
unsquared line, for any integer oracle answer. -/
theorem primePowerRootOutput_spec (hT : IsMultiplicationTable θ T)
    (hOne : θ.equivFun.symm (fun i => (primePowerUnitRow T i : ℚ)) = 1)
    (widePos : 0 < primePowerWrittenTraceDenominator T*p)
    (I : FractionalIdealOf F) (hI : I ≠ 0) {E : Matrix (Fin n) (Fin n) ℚ} {h : Fin n → ℚ} {s : ℚ}
    (hs : 0 < s) (hH : ∀ v : Place F, 0 < v (θ.equivFun.symm h))
    (he : IsZBasis (sharpMod (directSumOfIdeals fun _ : Fin 1 => I^2))
      (fun j _ => θ.equivFun.symm (E j)))
    (y : Fin n → ℤ) (ans : (Fin n → ℚ) × ℚ)
    (accepted : primePowerRootOutput p T
      E h s y = some ans) :
    let H := θ.equivFun.symm h
    let M := powerLine I H hH 1
    let φ := formMatrix (θ.equivFun.symm ans.1)
    M.IsIntegralForm φ ∧ 0 < ans.2 ∧
      TotLe φ ((ans.2 : F) • formMatrix H) ∧
      (ans.2 : ℝ) ≤ 320*((primePowerWrittenTraceDenominator T*p : ℕ) : ℝ)*n*√(periodRootLog n : ℝ)*√(s : ℝ) := by
  let H := θ.equivFun.symm h
  let ρ := periodRootTolerance (primePowerWrittenTraceDenominator T*p) n s
  let z := primePowerLatticeAnswer T (fun j (_ : Fin 1) => E j) y 0
  let e (j : Fin n) (_ : Fin 1) := θ.equivFun.symm (E j)
  let M₂ := powerLine I H hH (2*1)
  have : M₂.Full := HermitianLattice.full_ofIdeals (fun _ => pow_ne_zero (2*1) hI) _
  have dn : finrank ℚ F = n := by simpa using Module.finrank_eq_card_basis θ
  have hn : 0 < n := dn ▸ finrank_pos
  have tol := periodRootTolerance_spec (primePowerWrittenTraceDenominator T*p) n widePos hn hs
  have he' : IsZBasis (sharpMod M₂.carrierModule) e := he
  have χ := primePowerLatticeAnswer_eq hT hOne (fun j (_ : Fin 1) => E j) y
  have mem : (fun _ : Fin 1 => θ.equivFun.symm z) ∈ dualModule M₂.carrierModule :=
    χ ▸ he'.ofCoordsOn_mem y
  change (if periodRootAccept T h z ρ then some ((4 : ℚ) • z, 20*ρ) else none) = some ans at accepted
  split at accepted
  next hpass =>
    have err := (primePowerRootAccept_iff hT h z ρ).1 hpass
    obtain ⟨integral,_,scale⟩ := periodRootForm_spec I H hH 1 (θ.equivFun.symm z) ρ tol.1 mem
      (fun v => by simpa only [pow_one] using err v)
    cases Option.some.inj accepted
    have newCoeff : θ.equivFun.symm ((4 : ℚ) • z) = (4 : F) * θ.equivFun.symm z := by
      rw [map_smul, Rat.smul_def, Rat.cast_ofNat]
    refine ⟨?_, mul_pos (by norm_num) tol.1, ?_, tol.2.2⟩
    · rw [newCoeff]
      exact integral
    · rw [newCoeff]
      simpa only [pow_one] using scale
  next _ => contradiction

set_option maxHeartbeats 1200000 in
/-- Validity and rejection probability for the written query. The
Gaussian-law bound is one quarter. A valid oracle answer law changes
that bound to at most one half. -/
theorem primePowerRootQuery_trial (hz : IsPrimitiveRoot ζ (p^(a+1))) (odd : 2 < p)
    (pres : IsPrimePowerPeriodPresentation ζ F θ A) (traceData : PrimePowerRealTraceData p a θ)
    (hT : IsMultiplicationTable θ T)
    (I : FractionalIdealOf F) (hI : I ≠ 0) (E : Matrix (Fin n) (Fin n) ℚ)
    (h a : Fin n → ℚ) (s : ℚ) (hs : 0 < s) (hH : ∀ v : Place F, 0 < v (θ.equivFun.symm h))
    (he : IsZBasis (sharpMod (directSumOfIdeals fun _ : Fin 1 => I^2)) (fun j _ => θ.equivFun.symm (E j)))
    (integral : (powerLine I (θ.equivFun.symm h) hH 2).IsIntegralForm (formMatrix (θ.equivFun.symm a)))
    (major : ∀ v : Place F, v (θ.equivFun.symm a) ≤ (s : ℝ) * (v (θ.equivFun.symm h))^2) :
    let J := primePowerRootQuery p T E h a s
    let failure : Set (Fin n → ℤ) := {y | primePowerRootOutput p T E h s y = none}
    J.Valid ∧ J.law.prob failure ≤ 1/4 ∧
      ∀ μ : PMF (Fin n → ℤ), J.Close μ → μ.prob failure ≤ 1/2 := by
  let H := θ.equivFun.symm h
  let φ := formMatrix (θ.equivFun.symm a)
  let ρ := periodRootTolerance (primePowerWrittenTraceDenominator T*p) n s
  let M := powerLine I H hH 2
  have : M.Full := HermitianLattice.full_ofIdeals (fun _ => pow_ne_zero 2 hI) _
  let e (j : Fin n) (_ : Fin 1) := θ.equivFun.symm (E j)
  let S := ((periodScalarWidth (primePowerWrittenTraceDenominator T*p) n s : ℚ) : F) * H^2
  let c (_ : Fin 1) := ((4*ρ : ℚ) : F) * H
  let J := primePowerRootQuery p T E h a s
  let failure : Set (Fin n → ℤ) := {y | primePowerRootOutput p T E h s y = none}
  have dn : finrank ℚ F = n := by simpa using Module.finrank_eq_card_basis θ
  have hn : 0 < n := dn ▸ finrank_pos
  have hp := (Fact.out : p.Prime).pos
  let t := primePowerWrittenTraceDenominator T
  obtain ⟨B₀, hB₀⟩ := pres.2.1
  have clear := primePowerTraceDenominator_spec traceData B₀ hB₀
  rw [← primePowerWrittenTraceDenominator_eq hT traceData] at clear
  have hOne := primePowerUnitRow_eq hT traceData
  have wt : 0 < t*p := Nat.mul_pos clear.1 hp
  have scale : ((t*p^2 : ℕ) : ℝ) ≤ ((t*p : ℕ) : ℝ)^2 := by
    have h : t*p^2 ≤ (t*p)^2 := by
      rw [mul_pow]
      exact Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide) _)
    exact_mod_cast h
  have he' : IsZBasis (sharpMod M.carrierModule) e := he
  have J_eq : J = primePowerInstOn (primePowerWrittenTraceDenominator T*p^2) e φ (formMatrix S) c false :=
    primePowerRootQuery_eq hT E h a s
  have hwidth := primePowerScalarWidth_spec wt H (θ.equivFun.symm a) 1 s hs hH (fun v => by simpa only [Nat.mul_one] using major v)
  rw [dn] at hwidth
  have tol := periodRootTolerance_spec (t*p) n wt hn hs
  have trace : ∑ v : Place F, (((formMatrix S).map v)⁻¹ * φ.map v).trace ≤
      1/(2^6*((t*p^2 : ℕ) : ℝ)) := by
    have scalePos : 0 < t*p^2 := Nat.mul_pos clear.1 (pow_pos hp _)
    refine hwidth.2.trans (one_div_le_one_div_of_le
      (mul_pos (by norm_num : (0 : ℝ) < 2^6) (Nat.cast_pos.2 scalePos)) ?_)
    exact mul_le_mul_of_nonneg_left scale (by positivity)
  have integralValues : M.HasIntegralValues φ := integral.val
  have valid : J.Valid := by
    rw [J_eq]
    exact (valid_primePowerInstOn (by omega) hz clear.1 clear.2.2 integralValues integral.totPos hwidth.1 trace he' c false).1
  have cap (v : Place F) : Real.log (20 * (finrank ℚ F : ℝ)) * finrank ℚ F * v S ≤
      ((ρ : ℝ) * (v H)^1)^2 := by
    have hv : v S = 64*((t*p : ℕ) : ℝ)^2*n*(s : ℝ)*(v H)^2 := by
      simp only [S, periodScalarWidth, map_mul, map_ratCast, map_pow, Rat.cast_mul, Rat.cast_pow,
        Rat.cast_ofNat, Rat.cast_natCast, map_ofNat, map_natCast]
      rfl
    rw [dn, hv, pow_one, mul_pow]
    calc
      _ = (Real.log (20*(n : ℝ)) * n * (64*((t*p : ℕ) : ℝ)^2*n*(s : ℝ))) * (v H)^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right tol.2.1 (sq_nonneg _)
  have bound := primePowerScalarGaussian_reject_quarter hz (by omega) clear.1 clear.2.2 integralValues integral.totPos
    hwidth.1 trace he' c false H 1 ρ tol.1.le hH cap
  have lawEq : J.law = (primePowerInstOn (primePowerWrittenTraceDenominator T*p^2) e φ (formMatrix S) c false).law := by
    let fixedLaw (Q : QL.SamplingInstance) (d : Q.D = n) : PMF (Fin n → ℤ) :=
      cast (congrArg (fun m => PMF (Fin m → ℤ)) d) Q.law
    have congrLaw {Q R : QL.SamplingInstance} (dQ : Q.D = n) (dR : R.D = n) (eq : Q = R) :
        fixedLaw Q dQ = fixedLaw R dR := by
      subst R
      rfl
    exact congrLaw rfl rfl J_eq
  have failureBound : J.law.prob failure ≤ 1/4 := by
    rw [lawEq]
    refine (PMF.pr_mono _ ?_).trans bound
    intro y hy
    change primePowerRootOutput p T E h s y = none at hy
    dsimp only [primePowerRootOutput] at hy
    split at hy
    next _ => contradiction
    next hfail =>
      refine mt ?_ hfail
      intro err
      apply (primePowerRootAccept_iff hT h (primePowerLatticeAnswer T (fun j (_ : Fin 1) => E j) y 0) ρ).2
      intro v
      have vErr := err v
      rw [← primePowerLatticeAnswer_eq hT hOne (fun j (_ : Fin 1) => E j) y] at vErr
      have vc : v (c 0) = 4*(ρ : ℝ)*v H := by
        simp only [c, map_mul, map_ratCast, Rat.cast_mul, Rat.cast_ofNat, map_ofNat]
      simpa only [vc, pow_one] using vErr
  refine ⟨valid, failureBound, fun μ close => ?_⟩
  have near : μ.totalVariation J.law ≤ (1/4 : ℝ) := by
    have e4 : J.eps = 1/4 := rfl
    change μ.totalVariation J.law ≤ (J.eps : ℝ) at close
    rw [e4] at close
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using close
  exact (PMF.pr_le_add_tv μ J.law failure).trans
    ((add_le_add failureBound near).trans (by norm_num))

end PrimeFiltration
