import PrimeFiltration.PeriodFieldArithmetic

namespace PrimeFiltration.OneField

open QL Matrix Module NumberField Finset

/-- A lower period's coordinate in the upper basis. The formula is the
trace against the cleared dual of the upper cell. -/
def periodInclusionEntry (p : ℕ) (lower upper : Finset ℕ) : ℚ :=
  (pairTraceQ p lower upper + (upper.card : ℚ) * lower.card) / ((p : ℚ) * upper.card)

def periodInclusionMatrix {n m : ℕ} (p : ℕ)
    (lower : Fin n → Finset ℕ) (upper : Fin m → Finset ℕ) : Matrix (Fin m) (Fin n) ℚ :=
  .of fun i j => periodInclusionEntry p (lower j) (upper i)

theorem periodInclusionEntry_poly {Γ : Ctx} {p : Γ.ι → ℕ}
    {lower upper : Γ.ι → Finset ℕ} (hp : Poly Γ p) (hl : Poly Γ lower) (hu : Poly Γ upper) :
    Poly Γ fun i => periodInclusionEntry (p i) (lower i) (upper i) := by
  have pair : Poly Γ fun i => pairTraceQ (p i) (lower i) (upper i) := by
    unfold pairTraceQ
    apply Poly.finset_sum (Poly.const (1 : ℚ)) hu
    apply Poly.finset_sum (Poly.const (1 : ℚ)) hl.weaken
    unfold powerTraceQ
    poly
  unfold periodInclusionEntry
  poly

theorem periodInclusionMatrix_poly {Γ : Ctx} {p n m : Γ.ι → ℕ}
    {lower : ∀ i, Fin (n i) → Finset ℕ} {upper : ∀ i, Fin (m i) → Finset ℕ}
    (hp : Poly Γ p) (hl : Poly Γ lower) (hu : Poly Γ upper) :
    Poly Γ fun i => periodInclusionMatrix (p i) (lower i) (upper i) := by
  apply Poly.lam hu.enum_of_fun
  apply Poly.lam hl.enum_of_fun.weaken
  apply periodInclusionEntry_poly hp.weaken.weaken <;> poly

variable {p n m : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K}
    {F L : IntermediateField ℚ K} {α : Basis (Fin n) ℚ F} {β : Basis (Fin m) ℚ L}
    {A : Fin n → Finset (ZMod p)} {B : Fin m → Finset (ZMod p)}

theorem periodInclusionMatrix_entry (hz : IsPrimitiveRoot ζ p) (h : F ≤ L)
    (hA : IsPeriodPresentation ζ F α A) (hB : IsPeriodPresentation ζ L β B)
    (sB : ∀ i, (B i).card = finrank L K) (i : Fin m) (j : Fin n) :
    periodInclusionMatrix p (fun a => (A a).image ZMod.val) (fun a => (B a).image ZMod.val) i j =
      β.repr (IntermediateField.inclusion h (α j)) i := by
  classical
  have excludes {E : IntermediateField ℚ K} {k : ℕ} {b : Basis (Fin k) ℚ E}
      {C : Fin k → Finset (ZMod p)} (pres : IsPeriodPresentation ζ E b C) (c : Fin k) : 0 ∉ C c := by
    obtain ⟨H, cosets⟩ := pres.1
    obtain ⟨r, hr⟩ := cosets c
    intro mem
    obtain ⟨u, eq⟩ := (hr 0).mp mem
    exact mul_ne_zero r.ne_zero (u : (ZMod p)ˣ).ne_zero eq.symm
  have apart (a b : Fin m) (ne : a ≠ b) : Disjoint (B a) (B b) :=
    disjoint_left.mpr fun t ta tb => ne ((hB.2.1 t (fun z => excludes hB a (z ▸ ta))).unique ta tb)
  have dual := realPeriodDual hz L β B hB.2.2.2 (excludes hB) hB.2.2.1 apart sB i
  let x := IntermediateField.inclusion h (α j)
  have pair := β.traceDual.traceDual_repr_apply x i
  rw [β.traceDual_traceDual, Algebra.traceForm_apply, mul_comm] at pair
  have mulTrace : (p : ℚ) * β.repr x i =
      Algebra.trace ℚ L (x * β i) - finrank L K * Algebra.trace ℚ L x := by
    rw [pair]
    calc
      _ = Algebra.trace ℚ L ((p : L) * (β.traceDual i * x)) := by
        rw [show (p : L) * (β.traceDual i * x) = p • (β.traceDual i * x) by simp [nsmul_eq_mul],
          map_nsmul, nsmul_eq_mul]
      _ = _ := by
        rw [← mul_assoc, dual, sub_mul, map_sub, mul_comm (β i),
          show (finrank L K : L) * x = finrank L K • x by simp [nsmul_eq_mul], map_nsmul, nsmul_eq_mul]
  have traceLift (y : L) : Algebra.trace ℚ K (y : K) = (finrank L K : ℚ) * Algebra.trace ℚ L y := by
    rw [← IntermediateField.algebraMap_apply, ← Algebra.trace_trace (S := L) (T := K),
      Algebra.trace_algebraMap, map_nsmul, nsmul_eq_mul]
  have pairFull : pairTraceQ p ((A j).image ZMod.val) ((B i).image ZMod.val) =
      Algebra.trace ℚ K (period ζ (A j) * period ζ (B i)) := by
    unfold pairTraceQ
    rw [sum_image (fun _ _ _ _ e => ZMod.val_injective p e)]
    simp only [sum_image (fun _ _ _ _ e => ZMod.val_injective p e), period, Finset.sum_mul,
      Finset.mul_sum, ← pow_add, map_sum, primePowerTrace hz, powerTraceQ, Nat.dvd_iff_mod_eq_zero]
  have liftX : (x : K) = period ζ (A j) := hA.2.2.2 j
  have traceX : Algebra.trace ℚ K (x : K) = -(↑(A j).card : ℚ) := by
    rw [liftX]
    exact tracePeriodNonzeroExponents hz _ (excludes hA j)
  simp only [periodInclusionMatrix, Matrix.of_apply, periodInclusionEntry, pairFull,
    card_image_of_injective _ (ZMod.val_injective p), sB i, ← liftX, ← hB.2.2.2 i]
  change (Algebra.trace ℚ K ((x * β i : L) : K) + (finrank L K : ℚ) * (A j).card) /
    ((p : ℚ) * finrank L K) = β.repr x i
  rw [← neg_neg (↑(A j).card : ℚ), ← traceX, mul_neg, ← sub_eq_add_neg, traceLift, traceLift]
  apply (div_eq_iff (mul_ne_zero (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
    (Nat.cast_ne_zero.2 (finrank_pos (R := L) (M := K)).ne'))).2
  linear_combination -(finrank L K : ℚ) * mulTrace

end PrimeFiltration.OneField
