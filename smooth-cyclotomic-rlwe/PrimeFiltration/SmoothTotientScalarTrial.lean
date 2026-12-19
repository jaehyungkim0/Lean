import PrimeFiltration.PrimePowerScalarBounds
import PrimeFiltration.PrimePowerScalarTrial
import PrimeFiltration.TableSamplerTail
import PrimeFiltration.SmoothTotientFirstMoment
import PrimeFiltration.TableLatticeAnswer

namespace PrimeFiltration

open QL OneField Module NumberField Matrix RankOne

/-- Sample the squared line using the prime-power trace scaling. -/
def smoothRootQuery {n : ℕ} (p : ℕ) (T : Fin n → Fin n → Fin n → ℚ)
    (E : Matrix (Fin n) (Fin n) ℚ) (h a : Fin n → ℚ) (s : ℚ) : QL.SamplingInstance :=
  let wide := n*p
  primePowerLatticeSampler (n*p^2) T (fun j (_ : Fin 1) => E j)
    (fun _ _ => a) (fun _ _ => periodRootWidthCoeff wide T h s)
    (fun _ => periodRootCenterCoeff h (periodRootTolerance wide n s)) false

noncomputable def smoothRootOutput {n : ℕ} (p : ℕ) (T : Fin n → Fin n → Fin n → ℚ)
    (E : Matrix (Fin n) (Fin n) ℚ) (h : Fin n → ℚ) (s : ℚ) (y : Fin n → ℤ) :
    Option ((Fin n → ℚ) × ℚ) :=
  let ρ := periodRootTolerance (n*p) n s
  let χ := tableLatticeAnswer T (fun j (_ : Fin 1) => E j) y 0
  if periodRootAccept T h χ ρ then some ((4 : ℚ) • χ, 20*ρ) else none

variable {p n : ℕ} [NeZero p] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ F}
    {T : Fin n → Fin n → Fin n → ℚ} [IsTotallyReal F]

omit [IsTotallyReal F] [NeZero p] [IsCyclotomicExtension {p} ℚ K] in
/-- The written query coincides with the intrinsic conductor-scaled
sampler for the powered line. -/
theorem smoothRootQuery_eq (hT : IsMultiplicationTable θ T) (E : Matrix (Fin n) (Fin n) ℚ) (h a : Fin n → ℚ) (s : ℚ) :
    let e (j : Fin n) (_ : Fin 1) := θ.equivFun.symm (E j)
    let H := θ.equivFun.symm h
    let S := ((periodScalarWidth (n*p) n s : ℚ) : F) * H^2
    let c (_ : Fin 1) := ((4*periodRootTolerance (n*p) n s : ℚ) : F) * H
    smoothRootQuery p T E h a s =
      primePowerInstOn (n*p^2) e (formMatrix (θ.equivFun.symm a)) (formMatrix S) c false := by
  dsimp only [smoothRootQuery]
  have width : θ.equivFun.symm (periodRootWidthCoeff (n*p) T h s) =
      ((periodScalarWidth (n*p) n s : ℚ) : F) *
        (θ.equivFun.symm h)^2 := by
    rw [periodRootWidthCoeff, map_smul, decode_periodProduct_of_table hT, Rat.smul_def, pow_two]
  have center : θ.equivFun.symm (periodRootCenterCoeff h (periodRootTolerance (n*p) n s)) =
      ((4*periodRootTolerance (n*p) n s : ℚ) : F) * θ.equivFun.symm h := by
    rw [periodRootCenterCoeff, map_smul, Rat.smul_def]
  refine (primePowerLatticeSampler_eq (r := 1) hT _
    (fun j _ => E j)
    (fun _ _ => a)
    (fun _ _ => periodRootWidthCoeff (n*p) T h s)
    (fun _ => periodRootCenterCoeff h (periodRootTolerance (n*p) n s))
    false).trans ?_
  let A₀ : Matrix (Fin 1) (Fin 1) (Fin n → ℚ) := fun _ _ => a
  let W₀ : Matrix (Fin 1) (Fin 1) (Fin n → ℚ) := fun _ _ =>
    periodRootWidthCoeff (n*p) T h s
  have A : A₀.map θ.equivFun.symm = formMatrix (θ.equivFun.symm a) := rfl
  have W : W₀.map θ.equivFun.symm =
      formMatrix (((periodScalarWidth (n*p) n s : ℚ) : F) *
        (θ.equivFun.symm h)^2) := Matrix.ext fun _ _ => width
  change primePowerInstOn _ _ (A₀.map θ.equivFun.symm) (W₀.map θ.equivFun.symm) _ false = _
  rw [A, W, center]

omit [NeZero p] [IsCyclotomicExtension {p} ℚ K] in
/-- Every accepted written answer is a positive integral form on the
unsquared line, for any integer oracle answer. -/
theorem smoothRootOutput_spec (hT : IsMultiplicationTable θ T)
    (widePos : 0 < n*p)
    (I : FractionalIdealOf F) (hI : I ≠ 0) {E : Matrix (Fin n) (Fin n) ℚ} {h : Fin n → ℚ} {s : ℚ}
    (hs : 0 < s) (hH : ∀ v : Place F, 0 < v (θ.equivFun.symm h))
    (he : IsZBasis (sharpMod (directSumOfIdeals fun _ : Fin 1 => I^2))
      (fun j _ => θ.equivFun.symm (E j)))
    (y : Fin n → ℤ) (ans : (Fin n → ℚ) × ℚ)
    (accepted : smoothRootOutput p T
      E h s y = some ans) :
    let H := θ.equivFun.symm h
    let M := powerLine I H hH 1
    let φ := formMatrix (θ.equivFun.symm ans.1)
    M.IsIntegralForm φ ∧ 0 < ans.2 ∧
      TotLe φ ((ans.2 : F) • formMatrix H) ∧
      (ans.2 : ℝ) ≤ 320*((n*p : ℕ) : ℝ)*n*√(periodRootLog n : ℝ)*√(s : ℝ) := by
  let H := θ.equivFun.symm h
  let ρ := periodRootTolerance (n*p) n s
  let z := tableLatticeAnswer T (fun j (_ : Fin 1) => E j) y 0
  let e (j : Fin n) (_ : Fin 1) := θ.equivFun.symm (E j)
  let M₂ := powerLine I H hH (2*1)
  have : M₂.Full := HermitianLattice.full_ofIdeals (fun _ => pow_ne_zero (2*1) hI) _
  have dn : finrank ℚ F = n := by simpa using Module.finrank_eq_card_basis θ
  have hn : 0 < n := dn ▸ finrank_pos
  have tol := periodRootTolerance_spec (n*p) n widePos hn hs
  have he' : IsZBasis (sharpMod M₂.carrierModule) e := he
  have χ := tableLatticeAnswer_eq hT (fun j (_ : Fin 1) => E j) y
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

omit [NeZero p] [IsCyclotomicExtension {p} ℚ K] [IsTotallyReal F] in
private theorem scalar_place_error (v : Place F) (u c : Fin 1 → F) :
    ‖complexValue (atPlace v (u-c)) (fun _ => 1)‖ = |v (u 0)-v (c 0)| := by
  simp [complexValue_apply, atPlace, dotProduct, Pi.sub_apply, map_sub,
    ← Complex.ofReal_sub]

omit [NeZero p] [IsCyclotomicExtension {p} ℚ K] [IsTotallyReal F] in
private theorem scalar_hermitian (x : F) (v : Place F) :
    hermitianProduct ((formMatrix x).map v) (fun _ => 1) = v x := by
  simp [hermitianProduct_apply, sesq_apply, dotProduct, mulVec, formMatrix]

private theorem degree_log_le {m : ℕ} (hm : 0 < m) :
    1 ≤ Real.log (20 * (m : ℝ)) := by
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  calc
    1 ≤ Real.log 20 := by interval
    _ ≤ Real.log (20 * (m : ℝ)) := Real.log_le_log (by norm_num) (by linarith)

omit [NeZero p] [IsCyclotomicExtension {p} ℚ K] in
theorem smoothScalarGaussian_reject_quarter {t : ℕ} (hp : 0 < p)
    {M : HermitianLattice F (Fin 1)} [M.Full]
    (clearSharp : ∀ x ∈ sharpMod M.carrierModule, (p : F) • x ∈ M.carrierModule)
    (ht : 0 < t) (clears : ∀ x : 𝓞 F, IsIntegral ℤ ((t : ℚ) * tr (x : F))) {D : ℕ} {φ : Matrix (Fin 1) (Fin 1) F}
    {S : F} (integral : M.HasIntegralValues φ) (pos : TotPos φ)
    (width : TotPos (formMatrix S))
    (trace : ∑ v : Place F, (((formMatrix S).map v)⁻¹ * φ.map v).trace ≤ 1/(2^6*((t*p^2 : ℕ) : ℝ)))
    {e : Fin D → Fin 1 → F} (he : IsZBasis (sharpMod M.carrierModule) e)
    (c : Fin 1 → F) (eighth : Bool) (H : F) (k : ℕ) (ρ : ℚ) (hρ : 0 ≤ ρ)
    (hH : ∀ v : Place F, 0 < v H)
    (cap : ∀ v : Place F, Real.log (20 * (finrank ℚ F : ℝ)) * finrank ℚ F * v S ≤
      ((ρ : ℝ) * (v H)^k)^2) :
    (primePowerInstOn (t*p^2) e φ (formMatrix S) c eighth).law.prob
      {y | ¬ ∀ v : Place F, |v (ofCoordsOn e y 0) - v (c 0)| ≤ (ρ : ℝ) * (v H)^k} ≤ 1/4 := by
  let x := Real.log (20 * (finrank ℚ F : ℝ))
  have x1 : 1 ≤ x := degree_log_le finrank_pos
  let μ := (primePowerInstOn (t*p^2) e φ (formMatrix S) c eighth).law
  let event (v : Place F) : Set (Fin D → ℤ) :=
    {y | ¬ ‖complexValue (atPlace v (ofCoordsOn e y - c)) (fun _ => 1)‖^2 ≤
      x * finrank ℚ F * hermitianProduct ((formMatrix S).map v) (fun _ => 1)}
  have tail (v : Place F) : μ.prob (event v) ≤ 5 * Real.exp (-x) :=
    tableInstOn_tail hp clearSharp ht clears integral pos width trace he c eighth v (fun _ => 1) x1
  refine (PMF.pr_le_sum_of_subset μ ?_).trans
    ((Finset.sum_le_sum fun v _ => tail v).trans ?_)
  · intro y hy
    by_contra! all
    apply hy
    intro v
    have inequality : ‖complexValue (atPlace v (ofCoordsOn e y - c)) (fun _ => 1)‖^2 ≤
        x * finrank ℚ F * hermitianProduct ((formMatrix S).map v) (fun _ => 1) :=
      not_not.mp (all v)
    rw [scalar_place_error, scalar_hermitian] at inequality
    exact le_of_sq_le_sq (inequality.trans (cap v)) (by positivity [hH v])
  · have npos : (0 : ℝ) < finrank ℚ F := by exact_mod_cast (finrank_pos (R := ℚ) (M := F))
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_place]
    dsimp only [x]
    rw [Real.exp_neg,
      Real.exp_log (by positivity)]
    field_simp
    norm_num

set_option maxHeartbeats 1200000 in
/-- Validity and rejection probability for the written query. The
Gaussian-law bound is one quarter. A valid oracle answer law changes
that bound to at most one half. -/
theorem smoothRootQuery_trial (root : IsPrimitiveRoot ζ p)
    (hT : IsMultiplicationTable θ T)
    (I : FractionalIdealOf F) (hI : I ≠ 0) (E : Matrix (Fin n) (Fin n) ℚ)
    (h a : Fin n → ℚ) (s : ℚ) (hs : 0 < s) (hH : ∀ v : Place F, 0 < v (θ.equivFun.symm h))
    (he : IsZBasis (sharpMod (directSumOfIdeals fun _ : Fin 1 => I^2)) (fun j _ => θ.equivFun.symm (E j)))
    (integral : (powerLine I (θ.equivFun.symm h) hH 2).IsIntegralForm (formMatrix (θ.equivFun.symm a)))
    (major : ∀ v : Place F, v (θ.equivFun.symm a) ≤ (s : ℝ) * (v (θ.equivFun.symm h))^2) :
    let J := smoothRootQuery p T E h a s
    let failure : Set (Fin n → ℤ) := {y | smoothRootOutput p T E h s y = none}
    J.Valid ∧ J.law.prob failure ≤ 1/4 ∧
      ∀ μ : PMF (Fin n → ℤ), J.Close μ → μ.prob failure ≤ 1/2 := by
  let H := θ.equivFun.symm h
  let φ := formMatrix (θ.equivFun.symm a)
  let ρ := periodRootTolerance (n*p) n s
  let M := powerLine I H hH 2
  have : M.Full := HermitianLattice.full_ofIdeals (fun _ => pow_ne_zero 2 hI) _
  let e (j : Fin n) (_ : Fin 1) := θ.equivFun.symm (E j)
  let S := ((periodScalarWidth (n*p) n s : ℚ) : F) * H^2
  let c (_ : Fin 1) := ((4*ρ : ℚ) : F) * H
  let J := smoothRootQuery p T E h a s
  let failure : Set (Fin n → ℤ) := {y | smoothRootOutput p T E h s y = none}
  have dn : finrank ℚ F = n := by simpa using Module.finrank_eq_card_basis θ
  have hn : 0 < n := dn ▸ finrank_pos
  have hp := NeZero.pos p
  let t := n
  have wt : 0 < t*p := Nat.mul_pos hn hp
  have scale : ((t*p^2 : ℕ) : ℝ) ≤ ((t*p : ℕ) : ℝ)^2 := by
    have h : t*p^2 ≤ (t*p)^2 := by
      rw [mul_pow]
      exact Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide) _)
    exact_mod_cast h
  have he' : IsZBasis (sharpMod M.carrierModule) e := he
  have J_eq : J = primePowerInstOn (n*p^2) e φ (formMatrix S) c false :=
    smoothRootQuery_eq hT E h a s
  have hwidth := primePowerScalarWidth_spec wt H (θ.equivFun.symm a) 1 s hs hH (fun v => by simpa only [Nat.mul_one] using major v)
  rw [dn] at hwidth
  have tol := periodRootTolerance_spec (t*p) n wt hn hs
  have trace : ∑ v : Place F, (((formMatrix S).map v)⁻¹ * φ.map v).trace ≤
      1/(2^6*((t*p^2 : ℕ) : ℝ)) := by
    have scalePos : 0 < t*p^2 := Nat.mul_pos hn (pow_pos hp _)
    refine hwidth.2.trans (one_div_le_one_div_of_le
      (mul_pos (by norm_num : (0 : ℝ) < 2^6) (Nat.cast_pos.2 scalePos)) ?_)
    exact mul_le_mul_of_nonneg_left scale (by positivity)
  have integralValues : M.HasIntegralValues φ := integral.val
  have clears (z : 𝓞 F) : IsIntegral ℤ ((n : ℚ) * tr (z : F)) := by
    simpa only [dn] using degree_mul_normalizedTrace_integral F z
  have valid : J.Valid := by
    rw [J_eq]
    exact (valid_tableInstOn hp (fun _ h => cyclotomic_smul_mem_of_mem_sharpMod root F h) hn clears integralValues integral.totPos hwidth.1 trace he' c false).1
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
  have bound := smoothScalarGaussian_reject_quarter hp (fun _ h => cyclotomic_smul_mem_of_mem_sharpMod root F h) hn clears integralValues integral.totPos
    hwidth.1 trace he' c false H 1 ρ tol.1.le hH cap
  have lawEq : J.law = (primePowerInstOn (n*p^2) e φ (formMatrix S) c false).law := by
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
    change smoothRootOutput p T E h s y = none at hy
    dsimp only [smoothRootOutput] at hy
    split at hy
    next _ => contradiction
    next hfail =>
      refine mt ?_ hfail
      intro err
      apply (primePowerRootAccept_iff hT h (tableLatticeAnswer T (fun j (_ : Fin 1) => E j) y 0) ρ).2
      intro v
      have vErr := err v
      rw [← tableLatticeAnswer_eq hT (fun j (_ : Fin 1) => E j) y] at vErr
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
