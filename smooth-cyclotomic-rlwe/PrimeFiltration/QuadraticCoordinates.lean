import PrimeFiltration.QuadraticPivot

/-! Compute the two-by-two multiplication matrix of a quadratic period
element directly from its conductor and its two written coefficients. -/

namespace PrimeFiltration.OneField

open Module Finset Matrix

variable {p : ℕ} [hp : Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin 2) ℚ F} {A : Fin 2 → Finset (ZMod p)}

private theorem quadraticCellSizes (pres : IsPeriodPresentation ζ F θ A) :
    (∀ i, (A i).card = Module.finrank F K) ∧ p = 2*Module.finrank F K + 1 := by
  classical
  have dim : Module.finrank ℚ F = 2 := by simp [Module.finrank_eq_card_basis θ]
  have tower := Module.finrank_mul_finrank ℚ F K
  rw [dim, IsCyclotomicExtension.Rat.finrank p K, Nat.totient_prime hp.out] at tower
  have ppos := hp.out.pos
  obtain ⟨⟨H, cosets⟩, partition, _⟩ := pres
  have hcard (i : Fin 2) : (A i).card = Fintype.card H := by
    obtain ⟨r, hr⟩ := cosets i
    let f : H ↪ ZMod p := ⟨fun h => (r : ZMod p) * ((h : (ZMod p)ˣ) : ZMod p), fun a b he =>
      Subtype.ext (Units.ext (mul_left_cancel₀ r.ne_zero he))⟩
    have eq : A i = univ.map f := by
      ext z
      rw [hr z, Finset.mem_map]
      constructor
      · rintro ⟨u, hu⟩
        exact ⟨u, mem_univ _, hu.symm⟩
      · rintro ⟨u, _, hu⟩
        exact ⟨u, hu.symm⟩
    simp [eq]
  have avoids (i : Fin 2) : 0 ∉ A i := by
    obtain ⟨r, hr⟩ := cosets i
    rintro mem
    obtain ⟨u, eq⟩ := (hr 0).mp mem
    exact (mul_ne_zero r.ne_zero (u : (ZMod p)ˣ).ne_zero) eq.symm
  have dis : (↑(univ : Finset (Fin 2)) : Set (Fin 2)).PairwiseDisjoint A := by
    intro i _ j _ ne
    apply Finset.disjoint_left.mpr
    intro a hi hj
    exact ne ((partition a (fun e => avoids i (e ▸ hi))).unique hi hj)
  have union : univ.biUnion A = univ.erase 0 := by
    ext a
    simp only [mem_biUnion, mem_univ, true_and, mem_erase, and_true]
    exact ⟨fun ⟨i, hi⟩ e => avoids i (e ▸ hi), fun nz => (partition a nz).exists⟩
  have count := congrArg Finset.card union
  rw [card_biUnion dis, Fin.sum_univ_two, hcard, hcard, card_erase_of_mem (mem_univ _),
    card_univ, ZMod.card] at count
  exact ⟨fun i => (hcard i).trans (by omega), by omega⟩

/-- Common arithmetic for the two periods. -/
theorem quadraticPeriodRelations (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ F θ A) :
    θ 0 + θ 1 = -1 ∧ θ 0 * θ 1 = (1-(p:F))/4 := by
  classical
  obtain ⟨size, conductor⟩ := quadraticCellSizes pres
  let d := Module.finrank F K
  have dpos : (0:ℚ) < d := by exact_mod_cast Module.finrank_pos
  have pd : (p:ℚ) = 2*(d:ℚ)+1 := by exact_mod_cast conductor
  obtain ⟨⟨H, cosets⟩, part, stable, lifts⟩ := pres
  have nozero (i : Fin 2) : 0 ∉ A i := by
    obtain ⟨r, hr⟩ := cosets i
    intro mem
    obtain ⟨u, eq⟩ := (hr 0).mp mem
    exact (mul_ne_zero r.ne_zero (u : (ZMod p)ˣ).ne_zero) eq.symm
  have tr (i : Fin 2) : Algebra.trace ℚ F (θ i) = -1 := by
    have h := tracePeriodNonzeroExponents hz (A i) (nozero i)
    rw [← lifts, ← IntermediateField.algebraMap_apply, ← Algebra.trace_trace (S := F) (T := K),
      Algebra.trace_algebraMap, map_nsmul, nsmul_eq_mul, size] at h
    change (d:ℚ)*_ = -(d:ℚ) at h
    nlinarith
  have gram (i j : Fin 2) : Algebra.trace ℚ F (θ i * θ j) = (if i=j then (p:ℚ) else 0) - d := by
    by_cases eq : i=j
    · subst j
      simpa using realPeriodTrace hz F _ _ _ _ (lifts i) (lifts i) (stable i) (.inl rfl) (size i) (size i)
    · have dis : Disjoint (A i) (A j) := by
        apply Finset.disjoint_left.mpr
        intro a hi hj
        exact eq ((part a (fun e => nozero i (e ▸ hi))).unique hi hj)
      have ne : A i ≠ A j := by
        intro e
        have empty := Finset.disjoint_iff_inter_eq_empty.mp dis
        rw [e, inter_self] at empty
        have h := size j
        rw [empty, card_empty] at h
        exact Module.finrank_pos.ne' h.symm
      simpa [ne, eq] using realPeriodTrace hz F _ _ _ _ (lifts i) (lifts j) (stable j)
        (.inr dis) (size i) (size j)
  have sum : θ 0 + θ 1 + 1 = 0 := by
    apply θ.traceDual.repr.injective
    ext i
    rw [θ.traceDual.repr.map_zero, Finsupp.zero_apply, Basis.traceDual_repr_apply, Algebra.traceForm_apply]
    simp only [add_mul, one_mul, map_add, tr, gram]
    fin_cases i <;> simp <;> linarith
  have first : θ 0 + θ 1 = -1 := by linear_combination sum
  let M := Algebra.leftMulMatrix θ (θ 0)
  have trace : M.trace = -1 := (Algebra.trace_eq_matrix_trace θ _).symm.trans (tr 0)
  have ch := quadraticIdentity θ (θ 0)
  change θ 0^2 + (M.det:F) = (M.trace:F)*θ 0 at ch
  rw [trace, Rat.cast_neg, Rat.cast_one, neg_one_mul] at ch
  have dt := congrArg (Algebra.trace ℚ F) ch
  have dim : Module.finrank ℚ F = 2 := by simp [Module.finrank_eq_card_basis θ]
  change Algebra.trace ℚ F (θ 0^2 + algebraMap ℚ F M.det) = _ at dt
  rw [map_add, Algebra.trace_algebraMap, dim, two_nsmul, map_neg, tr, pow_two, gram] at dt
  simp only [↓reduceIte] at dt
  have det : M.det = (1-(p:ℚ))/4 := by linarith
  rw [det] at ch
  push_cast at ch
  exact ⟨first, by linear_combination (θ 0)*sum - ch⟩

/-- In the period basis the scalar 1 has both coefficients -1. -/
def periodMulMatrix (p : ℕ) (c : Fin 2 → ℚ) : Matrix (Fin 2) (Fin 2) ℚ :=
  let d := ((p:ℚ)-1)/4
  !![-(d+1)*c 0+d*c 1, d*c 0-d*c 1;
     -d*c 0+d*c 1, d*c 0-(d+1)*c 1]

theorem periodMulMatrix_correct (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ F θ A)
    (c : Fin 2 → ℚ) :
    periodMulMatrix p c = Algebra.leftMulMatrix θ (θ.equivFun.symm c) := by
  obtain ⟨hs, hp'⟩ := quadraticPeriodRelations hz pres
  let d : ℚ := ((p:ℚ)-1)/4
  have dd : (d:F) = ((p:F)-1)/4 := by simp [d]
  have square0 : θ 0 * θ 0 = -(d+1:F)*θ 0 - d*θ 1 := by
    rw [dd]
    linear_combination (θ 0 + ((p:F)-1)/4)*hs - hp'
  have square1 : θ 1 * θ 1 = - (d:F)*θ 0 - (d+1:F)*θ 1 := by
    rw [dd]
    linear_combination (θ 1 + ((p:F)-1)/4)*hs - hp'
  have mixed : θ 0 * θ 1 = (d:F)*θ 0 + d*θ 1 := by
    rw [dd]
    linear_combination hp' - ((p:F)-1)/4*hs
  have col (j : Fin 2) : θ.equivFun.symm ((periodMulMatrix p c) · j) = θ.equivFun.symm c * θ j := by
    have cast (q : ℚ) : algebraMap ℚ F q = (q:F) := rfl
    simp only [Basis.equivFun_symm_apply, Fin.sum_univ_two, Algebra.smul_def, cast]
    fin_cases j
    · change (((-(d+1)*c 0+d*c 1 : ℚ):F)*θ 0 + ((-d*c 0+d*c 1 : ℚ):F)*θ 1) = _
      push_cast
      linear_combination -(c 0:F)*square0 - (c 1:F)*mixed
    · change (((d*c 0-d*c 1 : ℚ):F)*θ 0 + ((d*c 0-(d+1)*c 1 : ℚ):F)*θ 1) = _
      push_cast
      linear_combination -(c 0:F)*mixed - (c 1:F)*square1
  ext i j
  have eq := congrArg (fun y => θ.equivFun y i) (col j)
  simpa only [LinearEquiv.apply_symm_apply, Basis.equivFun_apply, Algebra.leftMulMatrix_eq_repr_mul]
    using eq

end PrimeFiltration.OneField
