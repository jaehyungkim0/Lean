import PrimeFiltration.SmoothTotientRootAnswer
import PrimeFiltration.PeriodRootScaleSize

namespace PrimeFiltration
open QL QL.P01 Matrix Finset RankOne

/-- A certificate that bounds the written coefficient vector independently
of the size of the preceding sampler answer. -/
def SmoothRootCertificate {n : ℕ} (p : ℕ) (T : Fin n → Fin n → Fin n → ℚ) (one : Fin n → ℚ)
    (x : WrittenLattice n 1) (k : ℕ)
    (cap : ℚ) (a : Fin n → ℚ) : Prop :=
  let d := tableRootPowerData T one x k
  ∃ y : Fin n → ℤ, a = (4 : ℚ) • tableLatticeAnswer T (fun j (_ : Fin 1) => d.2 j) y 0 ∧ ∀ j,
    |(y j : ℝ)| ≤ (cap : ℝ)*(periodCoeffBound p d.1 : ℝ)*(periodCoeffBound p (d.2 j) : ℝ)

private theorem coeffBound_nonneg {n : ℕ} (p : ℕ) (z : Fin n → ℚ) :
    0 ≤ (periodCoeffBound p z : ℝ) :=
  Rat.cast_nonneg.2 (by unfold periodCoeffBound; positivity)

theorem smoothRootCertificate_small {Γ : Ctx} {p n k : Γ.ι → ℕ} {cap : Γ.ι → ℚ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ} {one : ∀ i, Fin (n i) → ℚ}
    {x : ∀ i, WrittenLattice (n i) 1}
    (hp : Poly Γ p) (hn : PolyU Γ n) (hk : PolyU Γ k) (hT : Poly Γ T) (hOne : Poly Γ one)
    (hx : Poly Γ x) (hcap : Poly Γ cap) (hcap0 : ∀ i, 0 ≤ cap i) :
    Small Γ (fun i => Fin (n i) → ℚ)
      fun i a => SmoothRootCertificate (p i) (T i) (one i) (x i) (k i) (cap i) a := by
  let d i := tableRootPowerData (T i) (one i) (x i) (k i)
  let h i := periodCoeffBound (p i) (d i).1
  let entries i := ∑ j : Fin (n i), periodCoeffBound (p i) ((d i).2 j)
  let upper i := ⌈cap i * h i * entries i⌉
  have en := PolyEnum.fin hn
  have hd := tableRootPowerData_poly hn hk hT hOne hx
  have hh : Poly Γ h := periodCoeffBound_poly hp hn hd.fst
  have he : Poly Γ entries := by
    apply Poly.finset_sum (Poly.const (1 : ℚ)) (Poly.finset_univ en)
    exact periodCoeffBound_poly hp.weaken hn.weaken (hd.snd.weaken.app Poly.var)
  have bound : Poly Γ upper := (hcap.rat_mul hh |>.rat_mul he).rat_ceil
  let P (i : Γ.ι) (y : Fin (n i) → ℤ) : Prop := ∀ j, |y j| ≤ upper i
  have smallY : Small Γ (fun i => Fin (n i) → ℤ) P := Small.finPi hn.bd (Small.int_abs_le bound)
  let Δ := Γ.ext (fun i => Fin (n i) → ℤ) P
  let z (i : Δ.ι) := (4 : ℚ) • tableLatticeAnswer (T i.1) (fun j (_ : Fin 1) => (d i.1).2 j) i.2.1 0
  have out : Poly Δ z := by
    have sample : Poly Δ fun i => i.2.1 := Poly.var
    let one := PolyEnum.fin (Poly.un_const (Γ := Δ) 1)
    have rows : Poly Δ fun i (j : Fin (n i.1)) (_ : Fin 1) => (d i.1).2 j :=
      Poly.lam en.weaken (Poly.lam one.weaken (hd.snd.weaken.weaken.weaken.app Poly.var.weaken))
    have a := (tableLatticeAnswer_poly hn.weaken (Poly.un_const 1) hn.weaken
      hT.weaken rows sample).app (Poly.const (0 : Fin 1))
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

end PrimeFiltration

namespace PrimeFiltration
open QL QL.P01 Matrix RankOne

/-- Reachable rational states have a bounded positive scale and are either the
seed or have an integer trace-coordinate certificate at their stage. -/
def SmoothChainHeight {n : ℕ} (m wide : ℕ) (T : Fin n → Fin n → Fin n → ℚ) (one : Fin n → ℚ)
    (x : WrittenLattice n 1) (J : ℕ)
    (seed : (Fin n → ℚ) × ℚ) (j : ℕ) (a : (Fin n → ℚ) × ℚ) : Prop :=
  0 < a.2 ∧ a.2 ≤ periodScaleCap wide n seed.2 ∧ a.2.den ∣ seed.2.den ∧
    (a.1 = seed.1 ∨ SmoothRootCertificate m T one x (2^(J-j)) (periodScaleCap wide n seed.2) a.1)

theorem smoothRankOneChain_stateSmall {Γ : Ctx} {m wide n J : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ} {one : ∀ i, Fin (n i) → ℚ}
    {x : ∀ i, WrittenLattice (n i) 1}
    {seed : ∀ i, (Fin (n i) → ℚ) × ℚ}
    (hm : Poly Γ m) (hw : Poly Γ wide) (hn : PolyU Γ n) (hJ : PolyU Γ J) (hPower : PolyU Γ fun i => 2^J i)
    (hT : Poly Γ T) (hOne : Poly Γ one) (hx : Poly Γ x)
    (hseed : Poly Γ seed) (positive : ∀ i, 0 < (seed i).2) :
    Small Γ (fun i => (Fin (n i) → ℚ) × ℚ)
      fun i a => ∃ j ≤ J i, SmoothChainHeight (m i) (wide i) (T i) (one i) (x i) (J i) (seed i) j a := by
  let Δ := Γ.ext (fun _ => ℕ) fun i j => j ≤ J i
  let B i := periodScaleCap (wide i) (n i) (seed i).2
  have hB : Poly Γ B := periodScaleCap_poly hw hn.toPoly hseed.snd
  have hB0 (i) : 0 ≤ B i := (positive i).le.trans (le_max_left _ _)
  have j : Poly Δ (fun i => i.2.1) := Poly.var
  have exponent : PolyU Δ fun i => 2^(J i.1-i.2.1) := by
    have diff := hJ.toPoly.weaken.nat_sub j
    have size := PolyU.of_le diff hJ.weaken fun _ => Nat.sub_le _ _
    exact PolyU.of_le ((Poly.const 2).nat_pow size) hPower.weaken fun _ =>
      Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
  have cert := smoothRootCertificate_small hm.weaken hn.weaken exponent hT.weaken hOne.weaken
    hx.weaken hB.weaken (fun i => hB0 i.1)
  have seedCoeff : Poly Δ fun i => (seed i.1).1 := hseed.fst.weaken
  have coeff := seedCoeff.small.or cert
  have scale := periodRootScale_small (Γ := Δ) hw.weaken hn.toPoly.weaken hseed.snd.weaken
  refine ((Small.nat_le hJ.toPoly).bind (coeff.prod scale)).mono ?_
  rintro i a ⟨j,hj,h⟩
  exact ⟨j,hj,h.2.2.2,h.1.le,h.2.1,h.2.2.1⟩

end PrimeFiltration
