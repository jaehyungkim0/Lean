import PrimeFiltration.PrimePowerScalarTrial
import PrimeFiltration.PeriodRootAlg

namespace PrimeFiltration

open QL Matrix OneField RankOne
open scoped ENNReal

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

theorem primePowerRootQuery_poly {Γ : Ctx} {p n : Γ.ι → ℕ} {s : Γ.ι → ℚ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {E : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℚ} {h a : ∀ i, Fin (n i) → ℚ}
    (hp : Poly Γ p) (hn : PolyU Γ n) (hT : Poly Γ T) (hE : Poly Γ E)
    (hh : Poly Γ h) (ha : Poly Γ a) (hs : Poly Γ s) :
    Poly Γ fun i => primePowerRootQuery (p i) (T i) (E i) (h i) (a i) (s i) := by
  have t := primePowerWrittenTraceDenominator_poly hn hT
  have wide := t.nat_mul hp
  have scale := t.nat_mul (hp.nat_pow (Poly.un_const 2))
  let one := PolyEnum.fin (Poly.un_const (Γ := Γ) 1)
  have row : Poly Γ fun i (j : Fin (n i)) (_ : Fin 1) => E i j :=
    Poly.lam (PolyEnum.fin hn) (Poly.lam one.weaken (hE.weaken.weaken.app Poly.var.weaken))
  have A : Poly Γ fun i (_ _ : Fin 1) => a i := Poly.lam one (Poly.lam one.weaken ha.weaken.weaken)
  have w := periodRootWidthCoeff_poly wide hn hT hh hs
  have W : Poly Γ fun i (_ _ : Fin 1) =>
      periodRootWidthCoeff (primePowerWrittenTraceDenominator (T i)*p i) (T i) (h i) (s i) :=
    Poly.lam one (Poly.lam one.weaken w.weaken.weaken)
  have c := periodRootCenterCoeff_poly hn hh (periodRootTolerance_poly wide hn.toPoly hs)
  exact primePowerLatticeSampler_poly hn (Poly.un_const 1) hn scale hT row A W
    (Poly.lam one c.weaken) (Poly.const false)

theorem primePowerRootOutput_poly {Γ : Ctx} {p n : Γ.ι → ℕ} {s : Γ.ι → ℚ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {E : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℚ} {h : ∀ i, Fin (n i) → ℚ}
    {y : ∀ i, Fin (n i) → ℤ}
    (hp : Poly Γ p) (hn : PolyU Γ n) (hT : Poly Γ T) (hE : Poly Γ E)
    (hh : Poly Γ h) (hs : Poly Γ s) (hy : Poly Γ y) :
    Poly Γ fun i => primePowerRootOutput (p i) (T i) (E i) (h i) (s i) (y i) := by
  have wide := (primePowerWrittenTraceDenominator_poly hn hT).nat_mul hp
  let one := PolyEnum.fin (Poly.un_const (Γ := Γ) 1)
  have row : Poly Γ fun i (j : Fin (n i)) (_ : Fin 1) => E i j :=
    Poly.lam (PolyEnum.fin hn) (Poly.lam one.weaken (hE.weaken.weaken.app Poly.var.weaken))
  have answer := primePowerLatticeAnswer_poly hn (Poly.un_const 1) hn hT row hy
  have χ := answer.app (Poly.const (0 : Fin 1))
  have hρ := periodRootTolerance_poly wide hn.toPoly hs
  have scaled : Poly Γ fun i => (4 : ℚ) • primePowerLatticeAnswer (T i) (fun j (_ : Fin 1) => E i j) (y i) 0 := by
    apply Poly.lam (PolyEnum.fin hn)
    exact (Poly.const 4).rat_mul (χ.weaken.app Poly.var)
  exact Poly.ite' (periodRootAccept_poly (PolyEnum.fin hn) hT hh χ hρ)
    (scaled.mk ((Poly.const (20 : ℚ)).rat_mul hρ)).some Poly.none

/-- One oracle call followed by the polynomial written acceptance test. -/
noncomputable def primePowerRootAlg {n : ℕ} (p : ℕ) (T : Fin n → Fin n → Fin n → ℚ)
    (E : Matrix (Fin n) (Fin n) ℚ) (h a : Fin n → ℚ) (s : ℚ) :
    Alg SamplingAndCoins (Option ((Fin n → ℚ) × ℚ)) :=
  (sample (primePowerRootQuery p T E h a s)).bind fun y =>
    Alg.step [] (primePowerRootOutput p T E h s y)

theorem primePowerRootAlg_feas {Γ : Ctx} {p n : Γ.ι → ℕ} {s : Γ.ι → ℚ} (cs : ℕ)
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {E : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℚ} {h a : ∀ i, Fin (n i) → ℚ}
    (hp : Poly Γ p) (hn : PolyU Γ n) (hT : Poly Γ T) (hE : Poly Γ E)
    (hh : Poly Γ h) (ha : Poly Γ a) (hs : Poly Γ s) :
    Feas Γ (fun _ => baseAns cs) fun i => primePowerRootAlg (p i) (T i) (E i) (h i) (a i) (s i) := by
  unfold primePowerRootAlg
  exact (Feas.sample (cs := cs) (primePowerRootQuery_poly hp hn hT hE hh ha hs)).bind
    (Feas.step [] (primePowerRootOutput_poly hp.weaken hn.weaken hT.weaken hE.weaken hh.weaken hs.weaken Poly.var))

theorem primePowerRootAlg_out {n : ℕ} (p : ℕ) (T : Fin n → Fin n → Fin n → ℚ)
    (E : Matrix (Fin n) (Fin n) ℚ) (h a : Fin n → ℚ) (s : ℚ)
    (answers : AllowedAnswers SamplingAndCoins) :
    (primePowerRootAlg p T E h a s).Sure answers fun ans => ∃ y, primePowerRootOutput p T E h s y = ans := by
  intro ans out
  obtain ⟨y, _, hy⟩ := Alg.out_bind.mp out
  exact ⟨y, (Alg.out_step.mp hy).symm⟩

theorem primePowerRootAlg_asks {n : ℕ} (p : ℕ) (T : Fin n → Fin n → Fin n → ℚ)
    (E : Matrix (Fin n) (Fin n) ℚ) (h a : Fin n → ℚ) (s : ℚ)
    (answers : AllowedAnswers SamplingAndCoins) (valid : (primePowerRootQuery p T E h a s).Valid) (hn : 1 ≤ n) :
    (primePowerRootAlg p T E h a s).Asks answers (OnInstance n) :=
  (asks_sample ⟨valid,hn,le_rfl⟩).bind fun _ _ => Alg.Asks.step

theorem primePowerRootAlg_reject {n : ℕ} (p : ℕ) (T : Fin n → Fin n → Fin n → ℚ)
    (E : Matrix (Fin n) (Fin n) ℚ) (h a : Fin n → ℚ) (s : ℚ)
    (valid : (primePowerRootQuery p T E h a s).Valid)
    (bound : ∀ μ : PMF (Fin n → ℤ), (primePowerRootQuery p T E h a s).Close μ →
      μ.prob {y | primePowerRootOutput p T E h s y = none} ≤ 1/2) :
    (primePowerRootAlg p T E h a s).prob gauss (· = none) ≤ 1/2 := by
  change (sample (primePowerRootQuery p T E h a s)).prob gauss
    (fun y => primePowerRootOutput p T E h s y = none) ≤ 1/2
  refine (Alg.prob_ask_le (L := gauss) (q := Sum.inl (primePowerRootQuery p T E h a s)) (r := 1/2)
    (P := fun y => primePowerRootOutput p T E h s y = none) fun μ hμ => bound μ (hμ.1 valid)).trans_eq ?_
  rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat, one_div]

end PrimeFiltration
