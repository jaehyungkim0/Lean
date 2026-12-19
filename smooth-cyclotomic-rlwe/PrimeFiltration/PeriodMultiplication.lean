import PrimeFiltration.PeriodPresentation
import QL.Data.Sets.Finset
import QL.Data.Ring.Sum

namespace PrimeFiltration
open QL Module NumberField Finset

/-- Full-field trace of a power, expressed as rational arithmetic in the
written conductor and an exponent. -/
def powerTraceQ (p a : ℕ) : ℚ := (if a % p = 0 then (p : ℚ) else 0) - 1

def pairTraceQ (p : ℕ) (s t : Finset ℕ) : ℚ :=
  ∑ b ∈ t, ∑ a ∈ s, powerTraceQ p (a + b)

def tripleTraceQ (p : ℕ) (s t u : Finset ℕ) : ℚ :=
  ∑ c ∈ u, ∑ b ∈ t, ∑ a ∈ s, powerTraceQ p (a + b + c)

/-- A structure constant in the written basis. The relative degree is the
common size of a period cell. -/
def periodMulEntry (p h : ℕ) (s t u : Finset ℕ) : ℚ :=
  (tripleTraceQ p s t u - h * pairTraceQ p s t) / ((p : ℚ) * h)

private theorem powerTraceQ_poly {Γ : Ctx} {p a : Γ.ι → ℕ} (hp : Poly Γ p) (ha : Poly Γ a) :
    Poly Γ fun i => powerTraceQ (p i) (a i) := by
  unfold powerTraceQ
  poly

theorem periodMulEntry_poly {Γ : Ctx} {p h : Γ.ι → ℕ} {s t u : Γ.ι → Finset ℕ}
    (hp : Poly Γ p) (hh : Poly Γ h) (hs : Poly Γ s) (ht : Poly Γ t) (hu : Poly Γ u) :
    Poly Γ fun i => periodMulEntry (p i) (h i) (s i) (t i) (u i) := by
  have pair : Poly Γ fun i => pairTraceQ (p i) (s i) (t i) := by
    unfold pairTraceQ
    apply Poly.finset_sum (Poly.const (1 : ℚ)) ht
    apply Poly.finset_sum (Poly.const (1 : ℚ)) hs.weaken
    apply powerTraceQ_poly hp.weaken.weaken
    poly
  have triple : Poly Γ fun i => tripleTraceQ (p i) (s i) (t i) (u i) := by
    unfold tripleTraceQ
    apply Poly.finset_sum (Poly.const (1 : ℚ)) hu
    apply Poly.finset_sum (Poly.const (1 : ℚ)) ht.weaken
    apply Poly.finset_sum (Poly.const (1 : ℚ)) hs.weaken.weaken
    apply powerTraceQ_poly hp.weaken.weaken.weaken
    poly
  unfold periodMulEntry
  poly

/-- The complete multiplication table read from the exponent cells. -/
def periodMultiplicationTable {n : ℕ} (p : ℕ) (cells : Fin n → Finset ℕ) :
    Fin n → Fin n → Fin n → ℚ :=
  fun i j k => periodMulEntry p (cells i).card (cells j) (cells k) (cells i)

theorem periodMultiplicationTable_poly {Γ : Ctx} {p n : Γ.ι → ℕ}
    {cells : ∀ i, Fin (n i) → Finset ℕ} (hp : Poly Γ p) (hc : Poly Γ cells) :
    Poly Γ fun i => periodMultiplicationTable (p i) (cells i) := by
  have en := hc.enum_of_fun
  apply Poly.lam en
  apply Poly.lam en.weaken
  apply Poly.lam en.weaken.weaken
  apply periodMulEntry_poly hp.weaken.weaken.weaken <;> poly

/-- Read the sorted cell lists in the target input format. -/
def readPeriodCells (n : ℕ) (cells : List (List ℕ)) : Fin n → Finset ℕ :=
  fun i => (cells.getD i.val []).toFinset

theorem readPeriodCells_poly {Γ : Ctx} {n : Γ.ι → ℕ} {cells : Γ.ι → List (List ℕ)}
    (hn : PolyU Γ n) (hc : Poly Γ cells) : Poly Γ fun i => readPeriodCells (n i) (cells i) := by
  apply Poly.lam (PolyEnum.fin hn)
  exact (hc.weaken.list_getD Poly.var.fin_val Poly.nil).list_toFinset

theorem readPeriodCells_write {p n : ℕ} (A : Fin n → Finset (ZMod p)) :
    readPeriodCells n (writeCells A) = fun i => (A i).image ZMod.val := by
  funext i
  simp [readPeriodCells, List.getD_eq_getElem?_getD, writeCells]

variable {p n : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ F} {A : Fin n → Finset (ZMod p)}

private theorem pairTraceQ_eq (hz : IsPrimitiveRoot ζ p) (s t : Finset (ZMod p)) :
    pairTraceQ p (s.image ZMod.val) (t.image ZMod.val) =
      Algebra.trace ℚ K (period ζ s * period ζ t) := by
  unfold pairTraceQ
  rw [sum_image (fun _ _ _ _ h => ZMod.val_injective p h)]
  simp only [sum_image (fun _ _ _ _ h => ZMod.val_injective p h), period, Finset.sum_mul,
    Finset.mul_sum, ← pow_add, map_sum, primePowerTrace hz, powerTraceQ, Nat.dvd_iff_mod_eq_zero]

private theorem tripleTraceQ_eq (hz : IsPrimitiveRoot ζ p) (s t u : Finset (ZMod p)) :
    tripleTraceQ p (s.image ZMod.val) (t.image ZMod.val) (u.image ZMod.val) =
      Algebra.trace ℚ K (period ζ s * period ζ t * period ζ u) := by
  unfold tripleTraceQ
  rw [sum_image (fun _ _ _ _ h => ZMod.val_injective p h)]
  simp only [sum_image (fun _ _ _ _ h => ZMod.val_injective p h), period, Finset.sum_mul,
    Finset.mul_sum, ← pow_add, map_sum, primePowerTrace hz, powerTraceQ, Nat.dvd_iff_mod_eq_zero]

/-- The computed structure constant is the actual coordinate of the product
in the Gaussian period basis. -/
theorem periodMulEntry_eq (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ F θ A)
    (size : ∀ i, (A i).card = finrank F K) (i j k : Fin n) :
    periodMulEntry p (A i).card ((A j).image ZMod.val) ((A k).image ZMod.val) ((A i).image ZMod.val) =
      θ.repr (θ j * θ k) i := by
  obtain ⟨⟨H, cells⟩, part, neg, lifts⟩ := pres
  have nozero (a : Fin n) : 0 ∉ A a := by
    obtain ⟨r, hr⟩ := cells a
    intro mem
    obtain ⟨u, eq⟩ := (hr 0).mp mem
    exact (mul_ne_zero r.ne_zero ((u : (ZMod p)ˣ).ne_zero)) eq.symm
  have apart (a b : Fin n) (ne : a ≠ b) : Disjoint (A a) (A b) := by
    refine disjoint_left.mpr fun t ta tb => ne ((part t (fun z => nozero a (z ▸ ta))).unique ta tb)
  have dual := realPeriodDual hz F θ A lifts nozero neg apart size i
  let x := θ j * θ k
  have pair := θ.traceDual.traceDual_repr_apply x i
  rw [θ.traceDual_traceDual, Algebra.traceForm_apply, mul_comm] at pair
  have mulTrace : (p : ℚ) * θ.repr x i =
      Algebra.trace ℚ F (x * θ i) - finrank F K * Algebra.trace ℚ F x := by
    rw [pair]
    calc
      _ = Algebra.trace ℚ F ((p : F) * (θ.traceDual i * x)) := by
        rw [show (p : F) * (θ.traceDual i * x) = p • (θ.traceDual i * x) by simp [nsmul_eq_mul],
          map_nsmul, nsmul_eq_mul]
      _ = _ := by
        rw [← mul_assoc, dual, sub_mul, map_sub, mul_comm (θ i),
          show (finrank F K : F) * x = finrank F K • x by simp [nsmul_eq_mul], map_nsmul, nsmul_eq_mul]
  have traceLift (y : F) :
      Algebra.trace ℚ K (y : K) = (finrank F K : ℚ) * Algebra.trace ℚ F y := by
    rw [← IntermediateField.algebraMap_apply, ← Algebra.trace_trace (S := F) (T := K),
      Algebra.trace_algebraMap, map_nsmul, nsmul_eq_mul]
  rw [periodMulEntry, pairTraceQ_eq hz, tripleTraceQ_eq hz, ← lifts i, ← lifts j, ← lifts k, size i]
  change (Algebra.trace ℚ K ((x * θ i : F) : K) -
    (finrank F K : ℚ) * Algebra.trace ℚ K (x : K)) / ((p : ℚ) * finrank F K) = θ.repr x i
  rw [traceLift, traceLift]
  have hp : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hh : (finrank F K : ℚ) ≠ 0 := by exact_mod_cast (finrank_pos (R := F) (M := K)).ne'
  apply (div_eq_iff (mul_ne_zero hp hh)).2
  linear_combination - (finrank F K : ℚ) * mulTrace

theorem periodMultiplicationTable_eq (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ F θ A)
    (size : ∀ i, (A i).card = finrank F K) (i j k : Fin n) :
    periodMultiplicationTable p (fun a => (A a).image ZMod.val) i j k = θ.repr (θ j * θ k) i := by
  unfold periodMultiplicationTable
  rw [Finset.card_image_of_injective _ (ZMod.val_injective p)]
  exact periodMulEntry_eq hz pres size i j k

end PrimeFiltration
