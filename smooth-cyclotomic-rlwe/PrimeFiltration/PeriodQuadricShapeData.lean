import PrimeFiltration.PeriodQuadricScales
import PrimeFiltration.PeriodTableauTerminalDataCost
import Mathlib.Analysis.Complex.ExponentialBounds

namespace PrimeFiltration.OneField
open QL QL.P01 QL.Shape QL.Square QL.Descent QL.Maps Matrix Module NumberField

variable {δ g j : ℕ}

noncomputable def writtenQuadricLowSet (hg : g ∈ Set.Ioo 0 δ) (j : ℕ) : Finset (AlphaEven hg (2*j)) :=
  Finset.univ.filter fun a => 2 ≤ a.1.size ∧ a.1.size < eStar (tg δ g)

noncomputable def writtenQuadricTolerances [Part3.Apps] [Pow2Rule] (p n : ℕ)
    (hg : g ∈ Set.Ioo 0 δ) (j : ℕ) (scale : AlphaEven hg (2*j) → ℚ) :
    AlphaEven hg (2*j) → ℚ :=
  fun a => writtenRoundingTolerance p n (nZ δ (2*j)) (epsNear δ g (2*j) a.1.sh) (scale a)

theorem writtenQuadricLowSet_eq {E : Type} [Field E] [NumberField E] [IsTotallyReal E]
    [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound] (U : LatData E (Fin δ))
    (hg : g ∈ Set.Ioo 0 δ) (hj : 2 ≤ j) :
    writtenQuadricLowSet hg j = periodQuadricLowSet (calculus U hg j) := by
  ext a
  have e := (valid_calculus U hg j hj).size_lt_two a
  change a.1.size < 2 ↔ a = ⊥ at e
  simp only [writtenQuadricLowSet, periodQuadricLowSet, Finset.mem_filter, Finset.mem_univ, true_and]
  have e' : a ≠ ⊥ ↔ 2 ≤ a.1.size := (not_congr e.symm).trans not_lt
  rw [e']
  rfl

theorem writtenQuadricTolerances_eq {E : Type} [Field E] [NumberField E]
    [Part3.Apps] [Pow2Rule] {p n : ℕ} (θ : Basis (Fin n) ℚ E) (U : LatData E (Fin δ))
    (hg : g ∈ Set.Ioo 0 δ) (scale : AlphaEven hg (2*j) → ℚ) :
    writtenQuadricTolerances p n hg j scale = periodQuadricTolerance (calculus U hg j) p scale := by
  have hn : finrank ℚ E = n := by simpa using finrank_eq_card_basis θ
  funext a
  simp only [writtenQuadricTolerances, periodQuadricTolerance, hn]
  rfl

theorem writtenQuadricLowSet_poly {Γ : Ctx} {δ g j : Γ.ι → ℕ}
    (hg : ∀ i, g i ∈ Set.Ioo 0 (δ i))
    (hδ : PolyU Γ δ) (hg' : Poly Γ g) (hj : PolyU Γ j)
    (roomBound : PBd Γ fun i => room (δ i) (2*(2*j i))) :
    Poly Γ fun i => writtenQuadricLowSet (hg i) (j i) := by
  let α i := AlphaEven (hg i) (2*j i)
  let Δ := Γ.all α
  have hm : PolyU Γ fun i => 2*j i := (Poly.un_const 2).un_mul hj
  have ha : PolyEnum Γ α := PolyEnum.alphaEven (hg := hg) hδ hg' hm roomBound
  have sz : Poly Δ fun q => q.2.1.1.size := Poly.var.val.alpha_size
  have t : Poly Γ fun i => tg (δ i) (g i) := hg'.nat_mul (hδ.toPoly.nat_sub hg')
  have lim : Poly Γ fun i => eStar (tg (δ i) (g i)) :=
    ((Poly.const 4).nat_mul t).nat_add (Poly.const 8)
  have compare : Poly Δ fun q => 2 ≤ q.2.1.1.size ∧ q.2.1.1.size < eStar (tg (δ q.1) (g q.1)) :=
    ((Poly.const 2).nat_le sz).and ((sz.nat_lt lim.weaken).le Ctx.Le.refl.sub)
  exact (Poly.finset_univ ha).finset_filter (compare.le (Ctx.Le.extMono (fun _ _ _ => trivial)))

set_option maxHeartbeats 1400000 in
theorem writtenQuadricTolerances_poly {Γ : Ctx} {p n δ g j : Γ.ι → ℕ}
    (hg : ∀ i, g i ∈ Set.Ioo 0 (δ i))
    {scale : ∀ i, AlphaEven (hg i) (2*j i) → ℚ}
    (hp : Poly Γ p) (hn : Poly Γ n) (hδ : PolyU Γ δ) (hg' : Poly Γ g) (hj : PolyU Γ j)
    (roomBound : PBd Γ fun i => room (δ i) (2*(2*j i))) (hs : Poly Γ scale) :
    Poly Γ fun i => writtenQuadricTolerances (p i) (n i) (hg i) (j i) (scale i) := by
  let α i := AlphaEven (hg i) (2*j i)
  let Δ := Γ.all α
  have hm : PolyU Γ fun i => 2*j i := (Poly.un_const 2).un_mul hj
  have ha : PolyEnum Γ α := PolyEnum.alphaEven (hg := hg) hδ hg' hm roomBound
  have hα : Poly Δ fun q => q.2.1.1 := Poly.var.val
  have sh : Poly Δ fun q => q.2.1.1.sh := hα.alpha_sh
  have g' : Poly Δ fun q => g q.1 := hg'.weaken
  have m' : Poly Δ fun q => 2*j q.1 := hm.toPoly.weaken
  have bound : PBd Δ fun q => q.2.1.1.sh.cols :=
    hm.bd.weaken.of_le fun q => q.2.1.1.cols_le
  have hχ := QL.Poly.epsNear (Γ := Δ) (δ := fun q => δ q.1) (g := fun q => g q.1)
    (m := fun q => 2*j q.1) (α := fun q => q.2.1.1.sh) g' m' sh bound
  have hZ : Poly Γ fun i => nZ (δ i) (2*j i) :=
    (hδ.toPoly.nat_mul hm.toPoly).nat_pow ((Poly.un_const 8).un_mul (hδ.un_pow 2))
  have targetScale : Poly Δ fun q => scale q.1 q.2.1 := hs.weaken.app Poly.var
  have out := writtenRoundingTolerance_poly (Γ := Δ) hp.weaken hn.weaken hZ.weaken hχ targetScale
  apply Poly.lam ha
  exact out.congr fun _ => rfl

theorem latticeRoundingTheta_one_le {p n m : ℕ} (hp : 0 < p) (hn : 0 < n) (hm : 0 < m) :
    1 ≤ latticeRoundingTheta p n m := by
  have pR : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.succ_le_iff.2 hp)
  have nR : (1 : ℝ) ≤ n := by exact_mod_cast (Nat.succ_le_iff.2 hn)
  have mR : (1 : ℝ) ≤ m := by exact_mod_cast (Nat.succ_le_iff.2 hm)
  have z : (20 : ℝ) ≤ 20 * n * m := by nlinarith
  have log : 1 ≤ Real.log (20 * n * m) :=
    (Real.le_log_iff_exp_le (by linarith)).2 (Real.exp_one_lt_three.le.trans (by linarith))
  have root := Real.one_le_sqrt.2 log
  unfold latticeRoundingTheta
  calc
    (1 : ℝ) = 1*1*1*1 := by norm_num
    _ ≤ _ := by gcongr; norm_num

end PrimeFiltration.OneField
