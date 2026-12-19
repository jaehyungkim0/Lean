import PrimeFiltration.PeriodRootPowerAnswer
import PrimeFiltration.PeriodRootScaleSize

namespace PrimeFiltration.RankOne
open QL QL.P01 Matrix Finset

/-- A certificate that bounds the written coefficient vector independently
of the size of the preceding sampler answer. -/
def PeriodRootCertificate {n : ℕ} (p : ℕ) (T : Fin n → Fin n → Fin n → ℚ)
    (D : Matrix (Fin n) (Fin n) ℚ) (x : WrittenLattice n 1) (k : ℕ)
    (cap : ℚ) (a : Fin n → ℚ) : Prop :=
  let d := periodRootPowerData T D x k
  ∃ y : Fin n → ℤ, a = (4 : ℚ) • periodLineAnswer T d.2 y ∧ ∀ j,
    |(y j : ℝ)| ≤ (cap : ℝ)*(periodCoeffBound p d.1 : ℝ)*(periodCoeffBound p (d.2 j) : ℝ)

private theorem coeffBound_nonneg {n : ℕ} (p : ℕ) (z : Fin n → ℚ) :
    0 ≤ (periodCoeffBound p z : ℝ) :=
  Rat.cast_nonneg.2 (by unfold periodCoeffBound; positivity)

theorem periodRootCertificate_small {Γ : Ctx} {p n k : Γ.ι → ℕ} {cap : Γ.ι → ℚ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {D : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℚ} {x : ∀ i, WrittenLattice (n i) 1}
    (hp : Poly Γ p) (hn : PolyU Γ n) (hk : PolyU Γ k) (hT : Poly Γ T)
    (hD : Poly Γ D) (hx : Poly Γ x) (hcap : Poly Γ cap) (hcap0 : ∀ i, 0 ≤ cap i) :
    Small Γ (fun i => Fin (n i) → ℚ)
      fun i a => PeriodRootCertificate (p i) (T i) (D i) (x i) (k i) (cap i) a := by
  let d i := periodRootPowerData (T i) (D i) (x i) (k i)
  let h i := periodCoeffBound (p i) (d i).1
  let entries i := ∑ j : Fin (n i), periodCoeffBound (p i) ((d i).2 j)
  let upper i := ⌈cap i * h i * entries i⌉
  have en := PolyEnum.fin hn
  have hd := periodRootPowerData_poly hn hk hT hD hx
  have hh : Poly Γ h := periodCoeffBound_poly hp hn hd.fst
  have he : Poly Γ entries := by
    apply Poly.finset_sum (Poly.const (1 : ℚ)) (Poly.finset_univ en)
    exact periodCoeffBound_poly hp.weaken hn.weaken (hd.snd.weaken.app Poly.var)
  have bound : Poly Γ upper := (hcap.rat_mul hh |>.rat_mul he).rat_ceil
  let P (i : Γ.ι) (y : Fin (n i) → ℤ) : Prop := ∀ j, |y j| ≤ upper i
  have smallY : Small Γ (fun i => Fin (n i) → ℤ) P := Small.finPi hn.bd (Small.int_abs_le bound)
  let Δ := Γ.ext (fun i => Fin (n i) → ℤ) P
  let z (i : Δ.ι) := (4 : ℚ) • periodLineAnswer (T i.1) (d i.1).2 i.2.1
  have out : Poly Δ z := by
    have sample : Poly Δ fun i => i.2.1 := Poly.var
    have a := periodLineAnswer_poly hn.weaken hT.weaken hd.snd.weaken sample
    apply Poly.lam en.weaken
    simp only [z, Pi.smul_apply, smul_eq_mul]
    exact (Poly.const 4).rat_mul (a.weaken.app Poly.var)
  refine (smallY.bind out.small).mono ?_
  intro i a ha
  obtain ⟨y,eq,le⟩ := ha
  refine ⟨y, ?_, eq⟩
  intro j
  have rle : (periodCoeffBound (p i) ((d i).2 j) : ℝ) ≤ (entries i : ℝ) := by
    push_cast [entries]
    exact single_le_sum (f := fun j => (periodCoeffBound (p i) ((d i).2 j) : ℝ))
      (fun k _ => coeffBound_nonneg ..) (mem_univ j)
  have grown := mul_le_mul_of_nonneg_left rle
    (mul_nonneg (Rat.cast_nonneg.2 (hcap0 i)) (coeffBound_nonneg (p i) (d i).1))
  have ceil : ((cap i * h i * entries i : ℚ) : ℝ) ≤ (upper i : ℝ) := by
    exact_mod_cast Int.le_ceil (cap i * h i * entries i)
  have actual := (le j).trans (grown.trans (by simpa only [Rat.cast_mul] using ceil))
  exact_mod_cast actual

end PrimeFiltration.RankOne

namespace PrimeFiltration.RankOne
open QL QL.P01 Matrix

/-- Reachable rational states have a bounded positive scale and are either the
seed or have an integer trace-coordinate certificate at their stage. -/
def PeriodChainHeight {n : ℕ} (p : ℕ) (T : Fin n → Fin n → Fin n → ℚ)
    (D : Matrix (Fin n) (Fin n) ℚ) (x : WrittenLattice n 1) (J : ℕ)
    (seed : (Fin n → ℚ) × ℚ) (j : ℕ) (a : (Fin n → ℚ) × ℚ) : Prop :=
  0 < a.2 ∧ a.2 ≤ periodScaleCap p n seed.2 ∧ a.2.den ∣ seed.2.den ∧
    (a.1 = seed.1 ∨ PeriodRootCertificate p T D x (2^(J-j)) (periodScaleCap p n seed.2) a.1)

theorem periodRankOneChain_stateSmall {Γ : Ctx} {p n J : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {D : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℚ} {x : ∀ i, WrittenLattice (n i) 1}
    {seed : ∀ i, (Fin (n i) → ℚ) × ℚ}
    (hp : Poly Γ p) (hn : PolyU Γ n) (hJ : PolyU Γ J) (hPower : PolyU Γ fun i => 2^J i)
    (hT : Poly Γ T) (hD : Poly Γ D) (hx : Poly Γ x)
    (hseed : Poly Γ seed) (positive : ∀ i, 0 < (seed i).2) :
    Small Γ (fun i => (Fin (n i) → ℚ) × ℚ)
      fun i a => ∃ j ≤ J i, PeriodChainHeight (p i) (T i) (D i) (x i) (J i) (seed i) j a := by
  let Δ := Γ.ext (fun _ => ℕ) fun i j => j ≤ J i
  let B i := periodScaleCap (p i) (n i) (seed i).2
  have hB : Poly Γ B := periodScaleCap_poly hp hn.toPoly hseed.snd
  have hB0 (i) : 0 ≤ B i := (positive i).le.trans (le_max_left _ _)
  have j : Poly Δ (fun i => i.2.1) := Poly.var
  have exponent : PolyU Δ fun i => 2^(J i.1-i.2.1) := by
    have diff := hJ.toPoly.weaken.nat_sub j
    have size := PolyU.of_le diff hJ.weaken fun _ => Nat.sub_le _ _
    exact PolyU.of_le ((Poly.const 2).nat_pow size) hPower.weaken fun _ =>
      Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
  have cert := periodRootCertificate_small hp.weaken hn.weaken exponent hT.weaken hD.weaken
    hx.weaken hB.weaken (fun i => hB0 i.1)
  have seedCoeff : Poly Δ fun i => (seed i.1).1 := hseed.fst.weaken
  have coeff := seedCoeff.small.or cert
  have scale := periodRootScale_small (Γ := Δ) hp.weaken hn.toPoly.weaken hseed.snd.weaken
  refine ((Small.nat_le hJ.toPoly).bind (coeff.prod scale)).mono ?_
  rintro i a ⟨j,hj,h⟩
  exact ⟨j,hj,h.2.2.2,h.1.le,h.2.1,h.2.2.1⟩

end PrimeFiltration.RankOne
