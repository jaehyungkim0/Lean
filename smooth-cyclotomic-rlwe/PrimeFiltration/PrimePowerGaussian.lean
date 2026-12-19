import PrimeFiltration.PrimePowerGramBlock
import QL.Gauss.Schmidt.Mass

namespace PrimeFiltration

open QL Matrix
open scoped Real Classical

/-- A common upper bound on the one-dimensional widths gives a
shift-independent bound for the full Gaussian mass. -/
theorem primePower_formMass_le_of_gsSq {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosDef) {s : ℝ} (hs : 0 < s)
    (lower : ∀ i, (s ^ 2)⁻¹ ≤ gsSq S i) (u : Fin n → ℝ) :
    formMass S u ≤ (1 + s) ^ n := by
  induction n with
  | zero => simp [formMass, gaussianSum, quad_apply]
  | succ n ih =>
    have h0 : 0 < S 0 0 := hS.diag_pos
    have diag : (s ^ 2)⁻¹ ≤ S 0 0 := lower 0
    have width : (√(S 0 0))⁻¹ ≤ s := by
      rw [inv_le_comm₀ (Real.sqrt_pos.2 h0) hs]
      have sq := Real.sqrt_le_sqrt diag
      rwa [Real.sqrt_inv, Real.sqrt_sq hs.le] at sq
    have hS' := posDef_schur hS
    have mass := ih hS' (fun i => lower i.succ) (Fin.tail u)
    have splitSum {f : (Fin (n + 1) → ℤ) → ℝ} (hf : Summable f) :
        ∑' z, f z = ∑' (z : Fin n → ℤ) (k : ℤ), f (Fin.cons k z) := by
      let equiv := (Equiv.prodComm (Fin n → ℤ) ℤ).trans (Fin.consEquiv fun _ : Fin (n + 1) => ℤ)
      rw [← equiv.tsum_eq f]
      exact (equiv.summable_iff.mpr hf).tsum_prod
    have each (z : Fin n → ℤ) :
        ∑' k : ℤ, Real.exp (-π * quad S (fun i => ((Fin.cons k z : Fin (n + 1) → ℤ) i : ℝ) - u i)) =
          Real.exp (-π * quad (schur S) (fun j => z j - Fin.tail u j)) *
            intMass (√(S 0 0))⁻¹ (u 0 + gsCenter S (Fin.cons 0 fun j => z j - Fin.tail u j) 0) := by
      rw [intMass, gaussianSum, ← tsum_mul_left]
      refine tsum_congr fun k => ?_
      have eq : (fun i => ((Fin.cons k z : Fin (n + 1) → ℤ) i : ℝ) - u i) =
          Fin.cons ((k : ℝ) - u 0) (fun j => (z j : ℝ) - Fin.tail u j) := by
        funext i
        cases i using Fin.cases <;> simp [Fin.tail]
      rw [eq, quad_cons hS.isSymm h0.ne', ← Real.exp_add, inv_pow, Real.sq_sqrt h0.le,
        div_inv_eq_mul]
      ring_nf
    have product : formMass S u ≤ formMass (schur S) (Fin.tail u) * (1 + s) := by
      rw [formMass, gaussianSum, splitSum (gaussSummable_form hS u),
        formMass, gaussianSum, ← tsum_mul_right]
      simp only [each]
      have bound (z : Fin n → ℤ) :=
        mul_le_mul_of_nonneg_left
          ((intMass_le_one_add (inv_pos.2 (Real.sqrt_pos.2 h0))
            (u 0 + gsCenter S (Fin.cons 0 fun j => z j - Fin.tail u j) 0)).trans
              (add_le_add_right width 1))
          (Real.exp_pos (-π * quad (schur S) fun j => z j - Fin.tail u j)).le
      have summable := (gaussSummable_form hS' (Fin.tail u)).mul_right (1 + s)
      exact (Summable.of_nonneg_of_le (fun _ => mul_nonneg (Real.exp_pos _).le
        (gaussianSum_nonneg _)) bound summable).tsum_le_tsum bound summable
    rw [pow_succ]
    exact product.trans (mul_le_mul_of_nonneg_right mass (by positivity))

/-- Each block (c(I-J/d)) has pivots at least (c/2)
when its size is strictly smaller than its denominator by at least one.
The labels may interleave, so no sorting of the basis is needed. -/
theorem primePower_gsSq_ge_of_blocks {α : Type*} {n : ℕ}
    (S : Matrix (Fin n) (Fin n) ℝ) (label : Fin n → α)
    (c : ℝ) (hc : 0 < c) (denom : α → ℝ)
    (gram : ∀ i j, S i j = c * ((if i = j then 1 else 0) -
      if label i = label j then 1 / denom (label i) else 0))
    (count : ∀ l, (Finset.univ.filter (fun i => label i = l)).card + (1 : ℝ) ≤ denom l) :
    ∀ i, c / 2 ≤ gsSq S i := by
  induction n generalizing denom with
  | zero => exact fun i => i.elim0
  | succ n ih =>
    let l0 := label 0
    let tail := label ∘ Fin.succ
    let denom' := fun l => if l = l0 then denom l - 1 else denom l
    have splitCard (l : α) :
        ((Finset.univ.filter (fun i => label i = l)).card : ℝ) =
          (if l0 = l then 1 else 0) + ((Finset.univ.filter (fun i => tail i = l)).card : ℝ) := by
      have cardEq {m : ℕ} (s : Finset (Fin m)) : (s.card : ℝ) = ∑ _ ∈ s, (1 : ℝ) := by simp
      simp only [cardEq, Finset.sum_filter]
      rw [Fin.sum_univ_succ]
      rfl
    have nextCount (l : α) :
        ((Finset.univ.filter (fun i => tail i = l)).card : ℝ) + 1 ≤ denom' l := by
      have bound := count l
      rw [splitCard] at bound
      by_cases eq : l = l0
      · simp [denom', eq] at bound ⊢
        linarith
      · have ne : l0 ≠ l := Ne.symm eq
        simpa [ne, eq, denom'] using bound
    have d2 : 2 ≤ denom l0 := by
      have bound := count l0
      rw [splitCard] at bound
      simp only [ite_true] at bound
      linarith [show (0 : ℝ) ≤ (Finset.univ.filter (fun i => tail i = l0)).card by positivity]
    have nextGram (i j : Fin n) : schur S i j = c * ((if i = j then 1 else 0) -
        if tail i = tail j then 1 / denom' (tail i) else 0) := by
      change S i.succ j.succ - S i.succ 0 * S 0 j.succ / S 0 0 = _
      simp only [gram, Fin.succ_inj, Fin.succ_ne_zero, Ne.symm (Fin.succ_ne_zero j),
        ite_true, ite_false]
      change c * ((if i = j then 1 else 0) - (if tail i = tail j then 1 / denom (tail i) else 0)) -
        c * (0 - (if tail i = l0 then 1 / denom (tail i) else 0)) *
          (c * (0 - (if l0 = tail j then 1 / denom l0 else 0))) /
          (c * (1 - 1 / denom l0)) = _
      by_cases hi : tail i = l0
      · by_cases hj : tail j = l0
        · simp only [hi, hj, denom', ite_true, zero_sub]
          rw [show c * -(1 / denom l0) = -(c / denom l0) by ring, ← pow_two]
          exact primePowerGram_schur_constant c (denom l0) (if i = j then 1 else 0)
            hc.ne' (by linarith) (by linarith)
        · simp [hi, Ne.symm hj]
      · simp [hi, denom']
    intro i
    cases i using Fin.cases with
    | zero =>
      rw [gsSq_zero, gram]
      simp only [ite_true]
      exact primePowerGram_pivot_ge c (denom l0) hc.le d2
    | succ i =>
      rw [gsSq_succ]
      exact ih (schur S) tail denom' nextGram nextCount i

/-- Scaling the normalized form to width `s` gives a shifted mass bound
once the pivots of the normalized form are at least one. -/
theorem primePower_formMass_le {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (symm : S.IsSymm) (pivots : ∀ i, 1 ≤ gsSq S i) {s : ℝ} (hs : 1 ≤ s)
    (u : Fin n → ℝ) : formMass ((s ^ 2)⁻¹ • S) u ≤ (2 * s) ^ n := by
  have pos : 0 < s := zero_lt_one.trans_le hs
  have posScale : 0 < (s ^ 2)⁻¹ := by positivity
  have hS := posDef_of_gsSq_pos symm (fun i => zero_lt_one.trans_le (pivots i))
  have bound : ∀ i, (s ^ 2)⁻¹ ≤ gsSq ((s ^ 2)⁻¹ • S) i := by
    intro i
    rw [gsSq_smul posScale.ne']
    exact le_mul_of_one_le_right posScale.le (pivots i)
  exact (primePower_formMass_le_of_gsSq (hS.smul posScale) pos bound u).trans
    (pow_le_pow_left₀ (by positivity) (by linarith) _)

/-- The basis starting with `1` has normalized pivots at least one.
Its remaining zero-residue block has size `t-1`, and the other blocks
have size at most `p-1`. -/
theorem primePower_gsSq_ge_of_unit_blocks {α : Type*} {n : ℕ}
    (S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (label : Fin n → α) (zeroLabel : α)
    (p h t : ℝ) (ht : 0 < t) (hscale : 2 ≤ p / t) (rel : h * t = p - 1)
    (first : S 0 0 = 1)
    (row : ∀ i : Fin n, S 0 i.succ = if label i = zeroLabel then -1 / t else 0)
    (col : ∀ i : Fin n, S i.succ 0 = if label i = zeroLabel then -1 / t else 0)
    (tail : ∀ i j : Fin n, S i.succ j.succ =
      ((if i = j then p else 0) -
        if label i = label j then (if label i = zeroLabel then h else 1) else 0) / t)
    (count : ∀ l, ((Finset.univ.filter (fun i => label i = l)).card : ℝ) + 1 ≤
      if l = zeroLabel then t else p) :
    ∀ i, 1 ≤ gsSq S i := by
  let d l := if l = zeroLabel then t else p
  have cpos : 0 < p / t := by linarith
  have gram (i j : Fin n) : schur S i j = (p / t) * ((if i = j then 1 else 0) -
      if label i = label j then 1 / d (label i) else 0) := by
    change S i.succ j.succ - S i.succ 0 * S 0 j.succ / S 0 0 = _
    rw [first, div_one, col, row, tail]
    by_cases eq : label i = label j
    · by_cases hz : label j = zeroLabel
      · simp only [eq, hz, ite_true, d, ← pow_two]
        rw [show (if i = j then p else 0) = p * (if i = j then 1 else 0) by split <;> simp]
        exact primePowerGram_project_one p h t (if i = j then 1 else 0) ht.ne' rel
      · have hp : p ≠ 0 := by
          have : 0 < p := (div_pos_iff_of_pos_right ht).mp cpos
          exact this.ne'
        simp only [eq, hz, ite_true, ite_false, d, mul_zero, sub_zero]
        rw [show (if i = j then p else 0) = p * (if i = j then 1 else 0) by split <;> simp]
        field_simp
    · have nz : ¬(label i = zeroLabel ∧ label j = zeroLabel) :=
        fun ⟨hi, hj⟩ => eq (hi.trans hj.symm)
      by_cases hz : label i = zeroLabel
      · have hj : label j ≠ zeroLabel := fun hj => nz ⟨hz, hj⟩
        simp [hz, hj, Ne.symm hj, apply_ite (fun x : ℝ => x / t), mul_ite]
      · simp [eq, hz, apply_ite (fun x : ℝ => x / t), mul_ite]
  intro i
  cases i using Fin.cases with
  | zero => rw [gsSq_zero, first]
  | succ i =>
    rw [gsSq_succ]
    have bound := primePower_gsSq_ge_of_blocks (schur S) label _ cpos d gram count i
    linarith

end PrimeFiltration
