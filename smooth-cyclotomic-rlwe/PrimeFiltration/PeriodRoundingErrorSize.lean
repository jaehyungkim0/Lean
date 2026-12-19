import PrimeFiltration.PeriodRoundingErrorBound
import PrimeFiltration.PeriodLatticeRoundingProgram

namespace PrimeFiltration.OneField
open QL Matrix Module NumberField

/-- A single rational bound for all coordinate errors in the exact test. -/
noncomputable def writtenRoundingErrorEnvelope {n r k : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (D : Matrix (Fin n) (Fin n) ℚ) (L : Fin k → Fin k → Fin r → ℚ)
    (cap : Matrix (Fin k) (Fin k) (Fin n → ℚ)) : ℚ :=
  (∑ j, ∑ q, |roundingLiftLeftInverse L j q|) *
    ((n : ℚ) * (∑ t, ∑ b, |D t b / n|) * (2*|(periodTraceGram T cap).trace|))

theorem roundingLiftLeftInverse_poly {Γ : Ctx} {r k : Γ.ι → ℕ}
    {L : ∀ i, Fin (k i) → Fin (k i) → Fin (r i) → ℚ}
    (hr : PolyU Γ r) (hk : PolyU Γ k) (hL : Poly Γ L) :
    Poly Γ fun i => roundingLiftLeftInverse (L i) := by
  let ek := PolyEnum.fin hk
  let er := PolyEnum.fin hr
  let ep := ek.prod ek
  have hM : Poly Γ fun i => roundingLiftMatrix (L i) := by
    apply Poly.lam ep
    exact (hL.weaken.app Poly.var.fst).app Poly.var.snd
  have htr := Poly.transpose er hM
  let gram := Poly.matrix_mul (Poly.const (1 : ℚ)) er htr hM
  exact Poly.matrix_mul (Poly.const (1 : ℚ)) ep gram.matrix_inv htr

private theorem matrixAbsSum_poly {Γ : Ctx} {R C : Γ.ι → Type}
    [∀ i, Fintype (R i)] [∀ i, Fintype (C i)] [∀ i, Enc (R i)] [∀ i, Enc (C i)]
    [∀ i, Enc.Injective (R i)] [∀ i, Enc.Injective (C i)] [∀ i, Enumeration (R i)] [∀ i, Enumeration (C i)]
    {A : ∀ i, Matrix (R i) (C i) ℚ} (hR : PolyEnum Γ R) (hC : PolyEnum Γ C) (hA : Poly Γ A) :
    Poly Γ fun i => ∑ a, ∑ b, |A i a b| := by
  apply Poly.finset_sum (Poly.const (1 : ℚ)) (Poly.finset_univ hR)
  apply Poly.finset_sum (Poly.const (1 : ℚ)) (Poly.finset_univ hC.weaken)
  exact ((hA.weaken.weaken.app Poly.var.weaken).app Poly.var).rat_abs

theorem writtenRoundingErrorEnvelope_poly {Γ : Ctx} {n r k : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {D : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℚ}
    {L : ∀ i, Fin (k i) → Fin (k i) → Fin (r i) → ℚ}
    {cap : ∀ i, Matrix (Fin (k i)) (Fin (k i)) (Fin (n i) → ℚ)}
    (hn : PolyU Γ n) (hr : PolyU Γ r) (hk : PolyU Γ k) (hT : Poly Γ T)
    (hD : Poly Γ D) (hL : Poly Γ L) (hcap : Poly Γ cap) :
    Poly Γ fun i => writtenRoundingErrorEnvelope (T i) (D i) (L i) (cap i) := by
  let ek := PolyEnum.fin hk
  let en := PolyEnum.fin hn
  let er := PolyEnum.fin hr
  have left := matrixAbsSum_poly er (ek.prod ek) (roundingLiftLeftInverse_poly hr hk hL)
  have D' : Poly Γ fun i => (of fun t b => D i t b / n i : Matrix (Fin (n i)) (Fin (n i)) ℚ) := by
    apply Poly.lam en
    apply Poly.lam en.weaken
    exact ((hD.weaken.weaken.app Poly.var.weaken).app Poly.var).rat_div hn.toPoly.weaken.weaken.rat_natCast
  have dual := matrixAbsSum_poly en en D'
  have trace := (Poly.trace (Poly.const (1 : ℚ)) (periodTraceGram_poly hT hcap)).rat_abs
  exact left.rat_mul ((hn.toPoly.rat_natCast.rat_mul dual).rat_mul ((Poly.const 2).rat_mul trace))

set_option maxHeartbeats 700000 in
theorem writtenRoundingErrorEnvelope_bound {p n r k : ℕ} [Fact p.Prime] {K : Type}
    [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ F} {A : Fin n → Finset (ZMod p)}
    (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ F θ A)
    (size : ∀ i, (A i).card = finrank F K) (L : Fin k → Fin k → Fin r → ℚ)
    (hinj : Function.Injective (roundingLiftMatrix L).mulVec)
    (cap : Matrix (Fin k) (Fin k) (Fin n → ℚ)) (c x : Fin r → Fin n → ℚ)
    (pass : periodRoundingAccept (periodMultiplicationTable p (fun i => (A i).image ZMod.val)) L cap c x)
    (j : Fin r) (t : Fin n) :
    let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
    |x j t-c j t| ≤ writtenRoundingErrorEnvelope T (periodSharpRows p n (writeCells A)) L cap := by
  let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
  let D := periodSharpRows p n (writeCells A)
  let R := roundingLiftLeftInverse L
  have bound := periodRoundingAccept_error_bound hz pres size L hinj cap c x pass j t
  dsimp only at bound
  have left : (∑ q, |R j q|) ≤ ∑ i, ∑ q, |R i q| :=
    Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun q _ => abs_nonneg (R i q)) (Finset.mem_univ j)
  have dual : (∑ b, |D t b / n|) ≤ ∑ a, ∑ b, |D a b / n| :=
    Finset.single_le_sum (fun a _ => Finset.sum_nonneg fun b _ => abs_nonneg (D a b / n)) (Finset.mem_univ t)
  calc
    _ ≤ |(∑ q, |R j q|) * ((n : ℚ) * (∑ b, |D t b / n|) * (2*(periodTraceGram T cap).trace))| :=
      bound.trans (le_abs_self _)
    _ = (∑ q, |R j q|) * ((n : ℚ) * (∑ b, |D t b / n|) * (2*|(periodTraceGram T cap).trace|)) := by
      simp only [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (∑ q, |R j q|)),
        abs_of_nonneg (by positivity : 0 ≤ (∑ b, |D t b / n|)),
        abs_of_nonneg (by positivity : (0 : ℚ) ≤ n), abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 2)]
    _ ≤ writtenRoundingErrorEnvelope T D L cap := by
      change _ ≤ (∑ i, ∑ q, |R i q|) * ((n : ℚ) * (∑ a, ∑ b, |D a b / n|) *
        (2*|(periodTraceGram T cap).trace|))
      gcongr

end PrimeFiltration.OneField
