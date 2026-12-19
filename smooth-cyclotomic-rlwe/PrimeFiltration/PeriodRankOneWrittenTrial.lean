import PrimeFiltration.PeriodLineSamplerWrite
import PrimeFiltration.PeriodRootTolerance
import QL.Prob.Pmf.Tv
import QL.P01.Form.Integral

namespace PrimeFiltration.RankOne
open QL OneField Module NumberField Matrix

noncomputable instance periodRootAcceptDecidable {n : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (h x : Fin n → ℚ) (ρ : ℚ) : Decidable (periodRootAccept T h x ρ) :=
  Classical.propDecidable _

/-- The rational coefficients used in the Gaussian query and its exact
rejection test. -/
def periodRootWidthCoeff {n : ℕ} (p : ℕ) (T : Fin n → Fin n → Fin n → ℚ)
    (h : Fin n → ℚ) (s : ℚ) : Fin n → ℚ :=
  (periodScalarWidth p n s) • periodProduct T h h

def periodRootCenterCoeff {n : ℕ} (h : Fin n → ℚ) (ρ : ℚ) : Fin n → ℚ :=
  (4*ρ : ℚ) • h

def periodRootQuery {n : ℕ} (p : ℕ) (T : Fin n → Fin n → Fin n → ℚ)
    (E : Matrix (Fin n) (Fin n) ℚ) (h a : Fin n → ℚ) (s : ℚ) : QL.SamplingInstance :=
  periodLineSampler p T E a (periodRootWidthCoeff p T h s)
    (periodRootCenterCoeff h (periodRootTolerance p n s)) false

noncomputable def periodRootOutput {n : ℕ} (p : ℕ) (T : Fin n → Fin n → Fin n → ℚ)
    (E : Matrix (Fin n) (Fin n) ℚ) (h : Fin n → ℚ) (s : ℚ) (y : Fin n → ℤ) :
    Option ((Fin n → ℚ) × ℚ) :=
  let ρ := periodRootTolerance p n s
  let χ := periodLineAnswer T E y
  if periodRootAccept T h χ ρ then some ((4 : ℚ) • χ, 20*ρ) else none

private theorem periodRootWidthCoeff_poly {Γ : Ctx} {p n : Γ.ι → ℕ} {s : Γ.ι → ℚ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ} {h : ∀ i, Fin (n i) → ℚ}
    (hp : Poly Γ p) (hn : PolyU Γ n) (hT : Poly Γ T) (hh : Poly Γ h) (hs : Poly Γ s) :
    Poly Γ fun i => periodRootWidthCoeff (p i) (T i) (h i) (s i) := by
  have hwidth : Poly Γ fun i => periodScalarWidth (p i) (n i) (s i) := by
    unfold periodScalarWidth
    poly
  have square := periodProduct_poly hT hh hh
  apply Poly.lam (PolyEnum.fin hn)
  simp only [periodRootWidthCoeff, Pi.smul_apply, smul_eq_mul]
  exact hwidth.weaken.rat_mul (square.weaken.app Poly.var)

private theorem periodRootCenterCoeff_poly {Γ : Ctx} {n : Γ.ι → ℕ}
    {h : ∀ i, Fin (n i) → ℚ} {ρ : Γ.ι → ℚ}
    (hn : PolyU Γ n) (hh : Poly Γ h) (hρ : Poly Γ ρ) :
    Poly Γ fun i => periodRootCenterCoeff (h i) (ρ i) := by
  apply Poly.lam (PolyEnum.fin hn)
  simp only [periodRootCenterCoeff, Pi.smul_apply, smul_eq_mul]
  exact ((Poly.const 4).rat_mul hρ.weaken).rat_mul (hh.weaken.app Poly.var)

theorem periodRootQuery_poly {Γ : Ctx} {p n : Γ.ι → ℕ} {s : Γ.ι → ℚ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {E : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℚ} {h a : ∀ i, Fin (n i) → ℚ}
    (hp : Poly Γ p) (hn : PolyU Γ n) (hT : Poly Γ T) (hE : Poly Γ E)
    (hh : Poly Γ h) (ha : Poly Γ a) (hs : Poly Γ s) :
    Poly Γ fun i => periodRootQuery (p i) (T i) (E i) (h i) (a i) (s i) :=
  periodLineSampler_poly hn hp hT hE ha (periodRootWidthCoeff_poly hp hn hT hh hs)
    (periodRootCenterCoeff_poly hn hh (periodRootTolerance_poly hp hn.toPoly hs)) (Poly.const false)

theorem periodRootOutput_poly {Γ : Ctx} {p n : Γ.ι → ℕ} {s : Γ.ι → ℚ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {E : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℚ} {h : ∀ i, Fin (n i) → ℚ}
    {y : ∀ i, Fin (n i) → ℤ}
    (hp : Poly Γ p) (hn : PolyU Γ n) (hT : Poly Γ T) (hE : Poly Γ E)
    (hh : Poly Γ h) (hs : Poly Γ s) (hy : Poly Γ y) :
    Poly Γ fun i => periodRootOutput (p i) (T i) (E i) (h i) (s i) (y i) := by
  have hρ := periodRootTolerance_poly hp hn.toPoly hs
  have χ := periodLineAnswer_poly hn hT hE hy
  have scaled : Poly Γ fun i => (4 : ℚ) • periodLineAnswer (T i) (E i) (y i) := by
    apply Poly.lam (PolyEnum.fin hn)
    simp only [Pi.smul_apply, smul_eq_mul]
    exact (Poly.const 4).rat_mul (χ.weaken.app Poly.var)
  have next := (Poly.const (20 : ℚ)).rat_mul hρ
  exact Poly.ite' (periodRootAccept_poly (PolyEnum.fin hn) hT hh χ hρ)
    (scaled.mk next).some Poly.none

variable {p n : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ F} {A : Fin n → Finset (ZMod p)} [IsTotallyReal F]

omit [IsTotallyReal F] in
/-- The written query coincides with the intrinsic conductor-scaled
sampler for the powered line. -/
theorem periodRootQuery_eq (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ F θ A)
    (size : ∀ i, (A i).card = finrank F K) (E : Matrix (Fin n) (Fin n) ℚ) (h a : Fin n → ℚ) (s : ℚ) :
    let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
    let e (j : Fin n) (_ : Fin 1) := θ.equivFun.symm (E j)
    let H := θ.equivFun.symm h
    let S := ((periodScalarWidth p n s : ℚ) : F) * H^2
    let c (_ : Fin 1) := ((4*periodRootTolerance p n s : ℚ) : F) * H
    periodRootQuery p T E h a s =
      periodInstOn p e (formMatrix (θ.equivFun.symm a)) (formMatrix S) c false := by
  dsimp only [periodRootQuery]
  rw [periodLineSampler_eq hz pres size]
  have width : θ.equivFun.symm (periodRootWidthCoeff p
      (periodMultiplicationTable p (fun i => (A i).image ZMod.val)) h s) =
      ((periodScalarWidth p n s : ℚ) : F) * (θ.equivFun.symm h)^2 := by
    rw [periodRootWidthCoeff, map_smul, decode_periodProduct hz pres size, Rat.smul_def, pow_two]
  have center : θ.equivFun.symm (periodRootCenterCoeff h (periodRootTolerance p n s)) =
      ((4*periodRootTolerance p n s : ℚ) : F) * θ.equivFun.symm h := by
    rw [periodRootCenterCoeff, map_smul, Rat.smul_def]
  rw [width, center]

/-- Every accepted written answer is a positive integral form on the
unsquared line, for any integer oracle answer. -/
theorem periodRootOutput_spec (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ F θ A)
    (size : ∀ i, (A i).card = finrank F K)
    (realField : ∀ w : F →+* ℂ, ∃ v : F →+* ℝ, w = Complex.ofRealHom.comp v)
    (I : FractionalIdealOf F) (hI : I ≠ 0) {E : Matrix (Fin n) (Fin n) ℚ} {h : Fin n → ℚ} {s : ℚ}
    (hs : 0 < s) (hH : ∀ v : Place F, 0 < v (θ.equivFun.symm h))
    (he : IsZBasis (sharpMod (directSumOfIdeals fun _ : Fin 1 => I^2))
      (fun j _ => θ.equivFun.symm (E j)))
    (y : Fin n → ℤ) (ans : (Fin n → ℚ) × ℚ)
    (accepted : periodRootOutput p (periodMultiplicationTable p (fun i => (A i).image ZMod.val))
      E h s y = some ans) :
    let H := θ.equivFun.symm h
    let M := powerLine I H hH 1
    let φ := formMatrix (θ.equivFun.symm ans.1)
    M.IsIntegralForm φ ∧ 0 < ans.2 ∧
      TotLe φ ((ans.2 : F) • formMatrix H) ∧
      (ans.2 : ℝ) ≤ 320*(p : ℝ)*n*√(periodRootLog n : ℝ)*√(s : ℝ) := by
  let H := θ.equivFun.symm h
  let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
  let ρ := periodRootTolerance p n s
  let z := periodLineAnswer T E y
  let e (j : Fin n) (_ : Fin 1) := θ.equivFun.symm (E j)
  let M₂ := powerLine I H hH (2*1)
  have : M₂.Full := HermitianLattice.full_ofIdeals (fun _ => pow_ne_zero (2*1) hI) _
  have dn : finrank ℚ F = n := by simpa using Module.finrank_eq_card_basis θ
  have hn : 0 < n := dn ▸ finrank_pos
  have tol := periodRootTolerance_spec p n (Fact.out : p.Prime).pos hn hs
  have he' : IsZBasis (sharpMod M₂.carrierModule) e := he
  have χ := periodLineAnswer_eq hz pres size E y
  have mem : (fun _ : Fin 1 => θ.equivFun.symm z) ∈ dualModule M₂.carrierModule :=
    χ ▸ he'.ofCoordsOn_mem y
  change (if periodRootAccept T h z ρ then some ((4 : ℚ) • z, 20*ρ) else none) = some ans at accepted
  split at accepted
  next hpass =>
    have err := (periodRootAccept_iff hz pres size realField h z ρ).1 hpass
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
theorem periodRootQuery_trial (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ F θ A)
    (size : ∀ i, (A i).card = finrank F K)
    (realField : ∀ w : F →+* ℂ, ∃ v : F →+* ℝ, w = Complex.ofRealHom.comp v)
    (I : FractionalIdealOf F) (hI : I ≠ 0) (E : Matrix (Fin n) (Fin n) ℚ)
    (h a : Fin n → ℚ) (s : ℚ) (hs : 0 < s) (hH : ∀ v : Place F, 0 < v (θ.equivFun.symm h))
    (he : IsZBasis (sharpMod (directSumOfIdeals fun _ : Fin 1 => I^2)) (fun j _ => θ.equivFun.symm (E j)))
    (integral : (powerLine I (θ.equivFun.symm h) hH 2).IsIntegralForm (formMatrix (θ.equivFun.symm a)))
    (major : ∀ v : Place F, v (θ.equivFun.symm a) ≤ (s : ℝ) * (v (θ.equivFun.symm h))^2) :
    let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
    let J := periodRootQuery p T E h a s
    let failure : Set (Fin n → ℤ) := {y | periodRootOutput p T E h s y = none}
    J.Valid ∧ J.law.prob failure ≤ 1/4 ∧
      ∀ μ : PMF (Fin n → ℤ), J.Close μ → μ.prob failure ≤ 1/2 := by
  let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
  let H := θ.equivFun.symm h
  let φ := formMatrix (θ.equivFun.symm a)
  let ρ := periodRootTolerance p n s
  let M := powerLine I H hH 2
  have : M.Full := HermitianLattice.full_ofIdeals (fun _ => pow_ne_zero 2 hI) _
  let e (j : Fin n) (_ : Fin 1) := θ.equivFun.symm (E j)
  let S := ((periodScalarWidth p n s : ℚ) : F) * H^2
  let c (_ : Fin 1) := ((4*ρ : ℚ) : F) * H
  let J := periodRootQuery p T E h a s
  let failure : Set (Fin n → ℤ) := {y | periodRootOutput p T E h s y = none}
  have dn : finrank ℚ F = n := by simpa using Module.finrank_eq_card_basis θ
  have hn : 0 < n := dn ▸ finrank_pos
  have hp := (Fact.out : p.Prime).pos
  have he' : IsZBasis (sharpMod M.carrierModule) e := he
  have J_eq : J = periodInstOn p e φ (formMatrix S) c false :=
    periodRootQuery_eq hz pres size E h a s
  have hwidth := periodScalarWidth_spec (p := p) H (θ.equivFun.symm a) 1 s hs hH (fun v => by simpa only [Nat.mul_one] using major v)
  rw [dn] at hwidth
  have tol := periodRootTolerance_spec p n hp hn hs
  have integralValues : M.HasIntegralValues φ := integral.val
  have valid : J.Valid := by
    rw [J_eq]
    exact (valid_periodInstOn hz integralValues integral.totPos hwidth.1 hwidth.2 he' c false).1
  have cap (v : Place F) : Real.log (20 * (finrank ℚ F : ℝ)) * finrank ℚ F * v S ≤
      ((ρ : ℝ) * (v H)^1)^2 := by
    have hv : v S = 64*(p : ℝ)^2*n*(s : ℝ)*(v H)^2 := by
      simp only [S, periodScalarWidth, map_mul, map_ratCast, map_pow, Rat.cast_mul, Rat.cast_pow,
        Rat.cast_ofNat, Rat.cast_natCast, map_ofNat, map_natCast]
    rw [dn, hv, pow_one, mul_pow]
    calc
      _ = (Real.log (20*(n : ℝ)) * n * (64*(p : ℝ)^2*n*(s : ℝ))) * (v H)^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right tol.2.1 (sq_nonneg _)
  have bound := periodScalarGaussian_reject_quarter hz integralValues integral.totPos
    hwidth.1 hwidth.2 he' c false H 1 ρ tol.1.le hH cap
  have lawEq : J.law = (periodInstOn p e φ (formMatrix S) c false).law := by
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
    change periodRootOutput p T E h s y = none at hy
    dsimp only [periodRootOutput] at hy
    split at hy
    next _ => contradiction
    next hfail =>
      refine mt ?_ hfail
      intro err
      apply (periodRootAccept_iff hz pres size realField h (periodLineAnswer T E y) ρ).2
      intro v
      have vErr := err v
      rw [← periodLineAnswer_eq hz pres size E y] at vErr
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

end PrimeFiltration.RankOne
