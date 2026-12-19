import PrimeFiltration.SmoothTotientTowerSearch

namespace PrimeFiltration

open QL Module NumberField OneField

/-- The state contains only the newly adjoined exponents, in reverse order.
The original input list is shared by every lookup. -/
noncomputable def fixedTowerAdvance (m n : ℕ) [NeZero m] (gs extra : List ℕ) : List ℕ :=
  ((fixedTowerNext m n (extra ++ gs)).map (fun g => g :: extra)).getD extra

noncomputable def fixedTowerPrefix (m n levels : ℕ) [NeZero m] (gs : List ℕ) : List ℕ :=
  (fixedTowerAdvance m n gs)^[levels] []

private theorem next_lt {m n a : ℕ} [NeZero m] {gs : List ℕ}
    (h : fixedTowerNext m n gs = some a) : a < m := by
  unfold fixedTowerNext at h
  split at h
  · exact List.mem_range.mp (List.mem_of_find?_eq_some h)
  · contradiction

private theorem prefix_size (m n k : ℕ) [NeZero m] (gs : List ℕ) :
    (fixedTowerPrefix m n k gs).length ≤ k ∧ ∀ a ∈ fixedTowerPrefix m n k gs, a ≤ m := by
  induction k with
  | zero => simp [fixedTowerPrefix]
  | succ k ih =>
    let prev := fixedTowerPrefix m n k gs
    simp only [fixedTowerPrefix, Function.iterate_succ_apply']
    change (fixedTowerAdvance m n gs (prev)).length ≤ k+1 ∧ ∀ a ∈ fixedTowerAdvance m n gs prev, a ≤ m
    unfold fixedTowerAdvance
    cases h : fixedTowerNext m n (prev ++ gs) with
    | none => exact ⟨ih.1.trans (Nat.le_succ _), ih.2⟩
    | some g =>
      change (g::prev).length ≤ k+1 ∧ ∀ a ∈ g::prev, a ≤ m
      exact ⟨Nat.succ_le_succ ih.1, List.forall_mem_cons.mpr ⟨(next_lt h).le, ih.2⟩⟩

theorem fixedTowerPrefix_poly {Γ : Ctx} {m n k : Γ.ι → ℕ} [∀ i, NeZero (m i)] {gs : Γ.ι → List ℕ}
    (hm : PolyU Γ m) (hn : PolyU Γ n) (hk : PolyU Γ k) (hg : Poly Γ gs) :
    Poly Γ fun i => fixedTowerPrefix (m i) (n i) (k i) (gs i) := by
  apply Poly.iterate hk Poly.nil
  · let Δ := Γ.ext (fun _ => List ℕ) (fun i x => ∃ j < k i, x = (fixedTowerAdvance (m i) (n i) (gs i))^[j] [])
    have state : Poly Δ (fun i => i.2.1) := Poly.var
    let next := fixedTowerNext_poly hm.weaken hn.weaken (state.list_append hg.weaken)
    exact (next.option_map (Poly.var.cons Poly.var.weaken)).option_getD Poly.var
  · apply ((Small.nat_le hm.toPoly).list hk.bd).mono
    rintro i x ⟨j, hj, rfl⟩
    have h := prefix_size (m i) (n i) j (gs i)
    exact ⟨h.1.trans hj, h.2⟩

/-- The iterated search reaches the rational field after at most log₂(m)
steps. The returned prefix is an actual list of automorphism exponents. -/
theorem fixedTowerPrefix_reaches_rationals {m : ℕ} [NeZero m] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {m} ℚ K] {ζ : K} (root : IsPrimitiveRoot ζ m) (gs : List (ZMod m)ˣ) :
    ∃ extra : List (ZMod m)ˣ,
      extra.map (fun g => g.val.val) =
        fixedTowerPrefix m (root.powerBasis ℚ).dim (Nat.log 2 m) (gs.map fun g => g.val.val) ∧
      finrank ℚ (cyclotomicFixedField K (extra ++ gs)) = 1 := by
  let n := (root.powerBasis ℚ).dim
  let exps (l : List (ZMod m)ˣ) := l.map fun g => g.val.val
  let deg (l : List (ZMod m)ˣ) := finrank ℚ (cyclotomicFixedField K l)
  have inv (j : ℕ) : ∃ extra : List (ZMod m)ˣ, exps extra = fixedTowerPrefix m n j (exps gs) ∧
      (deg (extra ++ gs) = 1 ∨ 2^j * deg (extra ++ gs) ≤ deg gs) := by
    induction j with
    | zero => exact ⟨[], rfl, Or.inr (by simp)⟩
    | succ j ih =>
      obtain ⟨extra, hx, bound⟩ := ih
      have update : fixedTowerPrefix m n (j+1) (exps gs) =
          fixedTowerAdvance m n (exps gs) (exps extra) := by
        rw [hx, fixedTowerPrefix, Function.iterate_succ_apply']; rfl
      have append : exps extra ++ exps gs = exps (extra ++ gs) := (List.map_append ..).symm
      let curr := extra ++ gs
      by_cases high : 1 < deg curr
      · obtain ⟨g, run, lower⟩ := fixedTowerNext_spec root curr high
        refine ⟨g::extra, ?_, Or.inr ?_⟩
        · rw [update, fixedTowerAdvance, append, run]; rfl
        · change 2^(j+1) * deg (g::curr) ≤ deg gs
          have hb := bound.resolve_left (Nat.ne_of_gt high)
          have q := periodTowerNextDegree_spec high
          change deg (g::curr) = periodTowerNextDegree (deg curr) at lower
          calc
            _ = 2^j * (2 * periodTowerNextDegree (deg curr)) := by rw [lower, pow_succ, Nat.mul_assoc]
            _ ≤ 2^j * deg curr := Nat.mul_le_mul_left _ (by
              rw [Nat.mul_comm]; exact (Nat.mul_le_mul_left _ q.1.two_le).trans_eq q.2.2.2)
            _ ≤ _ := hb
      · have pos : 0 < deg curr := finrank_pos
        have one : deg curr = 1 := by omega
        refine ⟨extra, ?_, Or.inl one⟩
        have len : (fixedIntegerRows m n (exps curr)).length = 1 := (fixedIntegerRows_length root curr).trans one
        rw [update, fixedTowerAdvance, append]
        simp [fixedTowerNext, len, curr]
  obtain ⟨extra, hx, lo⟩ := inv (Nat.log 2 m)
  refine ⟨extra, hx, lo.elim id fun bound => ?_⟩
  have ambient := finrank_mul_finrank ℚ (cyclotomicFixedField K gs) K
  rw [IsCyclotomicExtension.Rat.finrank m K] at ambient
  have d_le := (Nat.le_of_dvd (Nat.totient_pos.mpr (NeZero.pos m)) (show deg gs ∣ m.totient from ⟨_, ambient.symm⟩)).trans (Nat.totient_le m)
  have cap := Nat.lt_pow_succ_log_self (by decide : 1 < 2) m
  have pos : 0 < deg (extra ++ gs) := finrank_pos
  change deg (extra ++ gs) = 1
  by_contra neq
  have high : 2 ≤ deg (extra ++ gs) := by omega
  have big := (Nat.mul_le_mul_left (2^Nat.log 2 m) high).trans (bound.trans d_le)
  exact (Nat.not_le_of_gt cap) (by simpa [pow_succ] using big)

end PrimeFiltration
