import PrimeFiltration.PeriodLineSharpBasis
import QL.Run.Texts.Sampling

namespace PrimeFiltration.RankOne
open QL QL.P01 OneField Module NumberField Matrix

/-- Normalized trace of a written element, by its multiplication matrix. -/
def periodNormalizedTrace {n : ℕ} (T : Fin n → Fin n → Fin n → ℚ) (a : Fin n → ℚ) : ℚ :=
  (periodRegular T a).trace/n

theorem periodNormalizedTrace_poly {Γ : Ctx} {n : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ} {a : ∀ i, Fin (n i) → ℚ}
    (hn : Poly Γ n) (hT : Poly Γ T) (ha : Poly Γ a) :
    Poly Γ fun i => periodNormalizedTrace (T i) (a i) :=
  (Poly.trace (Poly.const (1 : ℚ)) (periodRegular_poly hT ha)).rat_div hn.rat_natCast

def periodLineTrGram {n : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (E : Matrix (Fin n) (Fin n) ℚ) (a : Fin n → ℚ) : Matrix (Fin n) (Fin n) ℚ :=
  of fun j k => periodNormalizedTrace T (periodProduct T (E j) (periodProduct T a (E k)))

theorem periodLineTrGram_poly {Γ : Ctx} {n : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {E : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℚ} {a : ∀ i, Fin (n i) → ℚ}
    (hn : PolyU Γ n) (hT : Poly Γ T) (hE : Poly Γ E) (ha : Poly Γ a) :
    Poly Γ fun i => periodLineTrGram (T i) (E i) (a i) := by
  let en := PolyEnum.fin hn
  apply Poly.lam en
  apply Poly.lam en.weaken
  exact periodNormalizedTrace_poly hn.toPoly.weaken.weaken hT.weaken.weaken
    (periodProduct_poly hT.weaken.weaken (hE.weaken.weaken.app Poly.var.weaken)
      (periodProduct_poly hT.weaken.weaken ha.weaken.weaken (hE.weaken.weaken.app Poly.var)))

/-- The Gaussian query using rational field coordinates. The widths and
center are scalar elements in the same presentation. -/
def periodLineSampler {n : ℕ} (p : ℕ) (T : Fin n → Fin n → Fin n → ℚ)
    (E : Matrix (Fin n) (Fin n) ℚ) (a S c : Fin n → ℚ) (eighth : Bool) : QL.SamplingInstance :=
  ⟨n, of fun j k => ((p : ℚ)^2 * periodLineTrGram T E a j k).num,
    periodLineTrGram T E S, fun j => periodNormalizedTrace T (periodProduct T c (E j)), eighth⟩

theorem periodLineSampler_poly {Γ : Ctx} {n p : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {E : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℚ} {a S c : ∀ i, Fin (n i) → ℚ} {eighth : Γ.ι → Bool}
    (hn : PolyU Γ n) (hp : Poly Γ p) (hT : Poly Γ T) (hE : Poly Γ E)
    (ha : Poly Γ a) (hS : Poly Γ S) (hc : Poly Γ c) (heighth : Poly Γ eighth) :
    Poly Γ fun i => periodLineSampler (p i) (T i) (E i) (a i) (S i) (c i) (eighth i) := by
  let en := PolyEnum.fin hn
  have b : Poly Γ fun i => (Matrix.of fun j k => ((p i : ℚ)^2 * periodLineTrGram (T i) (E i) (a i) j k).num : Matrix (Fin (n i)) (Fin (n i)) ℤ) := by
    apply Poly.lam en
    apply Poly.lam en.weaken
    simp only [Matrix.of_apply]
    exact ((hp.weaken.weaken.rat_natCast.rat_pow (Poly.un_const 2)).rat_mul
      (((periodLineTrGram_poly hn hT hE ha).weaken.weaken.app Poly.var.weaken).app Poly.var)).rat_num
  have c : Poly Γ fun i j => periodNormalizedTrace (T i) (periodProduct (T i) (c i) (E i j)) := by
    apply Poly.lam en
    exact periodNormalizedTrace_poly hn.toPoly.weaken hT.weaken
      (periodProduct_poly hT.weaken hc.weaken (hE.weaken.app Poly.var))
  exact Poly.samplingInstance b (periodLineTrGram_poly hn hT hE hS) c heighth

variable {p n : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ F} {A : Fin n → Finset (ZMod p)}

theorem periodNormalizedTrace_eq (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ F θ A)
    (size : ∀ i, (A i).card = finrank F K) (a : Fin n → ℚ) :
    let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
    periodNormalizedTrace T a = tr (θ.equivFun.symm a) := by
  dsimp only [periodNormalizedTrace]
  rw [periodRegular_eq hz pres size, ← Algebra.trace_eq_matrix_trace θ, tr_apply,
    Module.finrank_eq_card_basis θ, Fintype.card_fin]

theorem periodLineTrGram_eq (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ F θ A)
    (size : ∀ i, (A i).card = finrank F K) (E : Matrix (Fin n) (Fin n) ℚ) (a : Fin n → ℚ) :
    let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
    periodLineTrGram T E a = trGram (formMatrix (θ.equivFun.symm a)) (fun j _ => θ.equivFun.symm (E j)) := by
  ext j k
  simp only [periodLineTrGram, trGram, formMatrix, Matrix.of_apply, dotProduct, mulVec, Fin.sum_univ_one]
  rw [periodNormalizedTrace_eq hz pres size, decode_periodProduct hz pres size, decode_periodProduct hz pres size]

theorem periodLineSampler_eq (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ F θ A)
    (size : ∀ i, (A i).card = finrank F K) (E : Matrix (Fin n) (Fin n) ℚ)
    (a S c : Fin n → ℚ) (b : Bool) :
    let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
    periodLineSampler p T E a S c b =
      periodInstOn p (fun j _ => θ.equivFun.symm (E j)) (formMatrix (θ.equivFun.symm a))
        (formMatrix (θ.equivFun.symm S)) (fun _ => θ.equivFun.symm c) b := by
  dsimp only [periodLineSampler, periodInstOn]
  rw [periodLineTrGram_eq hz pres size, periodLineTrGram_eq hz pres size]
  congr 1
  funext j
  simp only [trVal, dotProduct, Fin.sum_univ_one]
  rw [periodNormalizedTrace_eq hz pres size, decode_periodProduct hz pres size]

end PrimeFiltration.RankOne

namespace PrimeFiltration.RankOne
open QL OneField Module NumberField Matrix

/-- Recover the written field value from its integral trace coordinates. -/
noncomputable def periodLineAnswer {n : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (E : Matrix (Fin n) (Fin n) ℚ) (y : Fin n → ℤ) : Fin n → ℚ :=
  Eᵀ *ᵥ ((periodLineTrGram T E (fun _ => -1))⁻¹ *ᵥ fun j => (y j : ℚ))

theorem periodLineAnswer_poly {Γ : Ctx} {n : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {E : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℚ} {y : ∀ i, Fin (n i) → ℤ}
    (hn : PolyU Γ n) (hT : Poly Γ T) (hE : Poly Γ E) (hy : Poly Γ y) :
    Poly Γ fun i => periodLineAnswer (T i) (E i) (y i) := by
  have one : Poly Γ fun i (_ : Fin (n i)) => (-1 : ℚ) :=
    Poly.lam (PolyEnum.fin hn) (Poly.const (-1 : ℚ))
  have gram := periodLineTrGram_poly hn hT hE one
  have int : Poly Γ fun i j => (y i j : ℚ) := by
    apply Poly.lam (PolyEnum.fin hn)
    exact (hy.weaken.app Poly.var).rat_intCast
  let en := PolyEnum.fin hn
  have trans : Poly Γ fun i => (E i)ᵀ := by
    apply Poly.lam en
    apply Poly.lam en.weaken
    exact (hE.weaken.weaken.app Poly.var).app Poly.var.weaken
  exact Poly.mulVec (Poly.const (1 : ℚ)) trans
    (Poly.mulVec (Poly.const (1 : ℚ)) gram.matrix_inv int)

variable {p n : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ F} {A : Fin n → Finset (ZMod p)}

theorem periodLineAnswer_eq (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ F θ A)
    (size : ∀ i, (A i).card = finrank F K) (E : Matrix (Fin n) (Fin n) ℚ) (y : Fin n → ℤ) :
    let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
    (fun _ : Fin 1 => θ.equivFun.symm (periodLineAnswer T E y)) =
      ofCoordsOn (fun j (_ : Fin 1) => θ.equivFun.symm (E j)) y := by
  let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
  let e (j : Fin n) (_ : Fin 1) := θ.equivFun.symm (E j)
  change (fun _ : Fin 1 => θ.equivFun.symm (periodLineAnswer T E y)) = ofCoordsOn e y
  have gram : periodLineTrGram T E (fun _ => -1) = trGram 1 e := by
    rw [periodLineTrGram_eq hz pres size, decode_periodOne hz pres]
    congr 1
    ext j k
    have eq : j = k := Subsingleton.elim _ _
    subst k
    simp [formMatrix]
  funext k
  unfold periodLineAnswer ofCoordsOn
  rw [gram]
  let z := (trGram 1 e)⁻¹ *ᵥ fun j => (y j : ℚ)
  have expansion : Eᵀ *ᵥ z = ∑ j, z j • E j := by
    funext t
    simp [mulVec, dotProduct, transpose_apply, mul_comm]
  change θ.equivFun.symm (Eᵀ *ᵥ z) = (∑ j, z j • e j) k
  rw [expansion, map_sum]
  simp [e]

end PrimeFiltration.RankOne
