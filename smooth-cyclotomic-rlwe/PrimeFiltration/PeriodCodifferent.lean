import PrimeFiltration.PeriodFieldArithmetic
import QL.NumberField.Ideal.Codifferent

namespace PrimeFiltration
open QL Module NumberField Matrix Finset

/-- Written generators for the normalized trace dual of the integers. -/
def periodSharpRows (p n : ℕ) (cells : List (List ℕ)) : Matrix (Fin n) (Fin n) ℚ :=
  fun i j => (n : ℚ)/p * ((if i = j then 1 else 0) + (readPeriodCells n cells i).card)

theorem periodSharpRows_poly {Γ : Ctx} {p n : Γ.ι → ℕ} {cells : Γ.ι → List (List ℕ)}
    (hp : Poly Γ p) (hn : PolyU Γ n) (hc : Poly Γ cells) :
    Poly Γ fun i => periodSharpRows (p i) (n i) (cells i) := by
  have dim := hn.toPoly
  have read := readPeriodCells_poly hn hc
  have en := PolyEnum.fin hn
  apply Poly.lam en
  apply Poly.lam en.weaken
  let Δ := (Γ.all fun i => Fin (n i)).all fun u => Fin (n u.1)
  have i : Poly Δ fun u => u.1.2.1 := Poly.var.weaken
  have j : Poly Δ fun u => u.2.1 := Poly.var
  exact (dim.weaken.weaken.rat_natCast.rat_div hp.weaken.weaken.rat_natCast).rat_mul
    ((Poly.ite' (i.eq j) (Poly.const (1 : ℚ)) (Poly.const (0 : ℚ))).rat_add
      ((read.weaken.weaken.app i).finset_card_nat.rat_natCast))

variable {p n : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ F} {A : Fin n → Finset (ZMod p)}

theorem presentedPeriodDual (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ F θ A)
    (size : ∀ i, (A i).card = finrank F K) (i : Fin n) :
    (p : F) * θ.traceDual i = θ i - finrank F K := by
  obtain ⟨⟨H, cells⟩, part, neg, lifts⟩ := pres
  have nozero (a : Fin n) : 0 ∉ A a := by
    obtain ⟨r, hr⟩ := cells a
    intro mem
    obtain ⟨u, eq⟩ := (hr 0).mp mem
    exact (mul_ne_zero r.ne_zero ((u : (ZMod p)ˣ).ne_zero)) eq.symm
  have apart (a b : Fin n) (ne : a ≠ b) : Disjoint (A a) (A b) := by
    exact disjoint_left.mpr fun t ta tb => ne ((part t (fun z => nozero a (z ▸ ta))).unique ta tb)
  exact realPeriodDual hz F θ A lifts nozero neg apart size i

/-- Each written generator is the corresponding normalized trace-dual basis
vector. It is computed from the target's exponent lists. -/
theorem periodSharpRows_eq (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ F θ A)
    (size : ∀ i, (A i).card = finrank F K) (i : Fin n) :
    θ.equivFun.symm (periodSharpRows p n (writeCells A) i) = (n : ℚ) • θ.traceDual i := by
  classical
  let read := θ.equivFun.symm
  have ones : read (fun _ => 1) = -1 := by
    have e : read (fun _ => 1) = -read (fun _ => -1) := by
      rw [← map_neg]
      congr
    rw [e, decode_periodOne hz pres]
  have basis : read (Pi.single i 1) = θ i := by
    rw [Basis.equivFun_symm_apply]
    simp [Pi.single_apply, eq_comm]
  have written : periodSharpRows p n (writeCells A) i =
      ((n : ℚ)/p) • (Pi.single i 1 + (finrank F K : ℚ) • (fun _ => 1)) := by
    funext j
    simp only [periodSharpRows, readPeriodCells_write, Finset.card_image_of_injective _ (ZMod.val_injective p),
      size i, Pi.smul_apply, Pi.add_apply, smul_eq_mul, mul_one, Pi.single_apply]
    by_cases e : i = j <;> simp [e, eq_comm]
  rw [written, LinearEquiv.map_smul, LinearEquiv.map_add, LinearEquiv.map_smul, basis, ones]
  simp only [Rat.smul_def, Rat.cast_div, Rat.cast_natCast]
  have eq := presentedPeriodDual hz pres size i
  have p0 : (p : F) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [mul_neg_one, ← sub_eq_add_neg, ← eq]
  field_simp

private theorem periodBasis_integral (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ F θ A)
    (j : Fin n) : IsIntegral ℤ (θ j) := by
  apply (isIntegral_algebraMap_iff (B := K)).mp
  change IsIntegral ℤ (θ j : K)
  rw [pres.2.2.2 j]
  exact IsIntegral.sum _ fun t _ => (hz.isIntegral (Fact.out : p.Prime).pos).pow t.val

/-- The rows span precisely the normalized trace-dual fractional ideal
used in the integral Gaussian input. -/
theorem periodSharpRows_span (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ F θ A)
    (size : ∀ i, (A i).card = finrank F K) :
    Submodule.span ℤ (Set.range fun j => θ.equivFun.symm (periodSharpRows p n (writeCells A) j)) =
      (sharp F : Submodule (𝓞 F) F).restrictScalars ℤ := by
  classical
  have dim : finrank ℚ F = n := by simpa using Module.finrank_eq_card_basis θ
  have n0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (dim ▸ Module.finrank_pos.ne')
  let u (i : Fin n) := (n : ℚ) • θ.traceDual i
  have trRow (i j : Fin n) : tr (u i * θ j) = if j=i then 1 else 0 := by
    rw [show u i * θ j = (n : ℚ) • (θ.traceDual i * θ j) by simp [u],
      tr_apply, map_smul, Basis.trace_traceDual_mul, smul_eq_mul, dim]
    exact mul_div_cancel_left₀ _ n0
  have uMem (i : Fin n) : u i ∈ sharp F := by
    apply QL.mem_sharp.2
    intro y hy
    obtain ⟨c,hc,_⟩ := (periodIntegralExpansion hz pres y).mp hy
    have int : IsIntegral ℤ (tr (u i * y)) := by
      rw [← hc, Finset.mul_sum, map_sum]
      apply IsIntegral.sum
      intro j _
      rw [mul_smul_comm, map_smul, smul_eq_mul, trRow]
      split
      · simpa only [mul_one] using (isIntegral_intCast (c j) : IsIntegral ℤ ((c j : ℤ) : ℚ))
      · simpa only [mul_zero] using (isIntegral_zero : IsIntegral ℤ (0 : ℚ))
    obtain ⟨z, he⟩ := IsIntegrallyClosed.isIntegral_iff.1 int
    exact ⟨z,he.symm⟩
  simp_rw [periodSharpRows_eq hz pres size]
  apply le_antisymm
  · apply Submodule.span_le.2
    intro y hy
    obtain ⟨i, e⟩ := hy
    rw [← e]
    exact uMem i
  · intro y hy
    change y ∈ sharp F at hy
    have expand : ∑ i, tr (y*θ i) • u i = y := by
      simp only [u, smul_smul, tr_apply, dim, div_mul_cancel₀ _ n0,
        ← Algebra.traceForm_apply, ← Basis.traceDual_repr_apply]
      exact θ.traceDual.sum_repr y
    rw [← expand]
    apply Submodule.sum_mem
    intro j _
    obtain ⟨z, zEq⟩ := QL.mem_sharp.1 hy (θ j) (periodBasis_integral hz pres j)
    rw [zEq]
    rw [show ((z : ℚ) • u j) = z • u j by simp [Algebra.smul_def]]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,rfl⟩)

end PrimeFiltration
