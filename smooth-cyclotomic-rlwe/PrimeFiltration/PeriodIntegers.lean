import PrimeFiltration.TraceDual
import PrimeFiltration.Target

/-! Integrality of the period coordinates in every presentation accepted by
the filtration target. -/

namespace PrimeFiltration

open NumberField Module
open scoped Classical

variable {p : ℕ} [hp : Fact p.Prime] {K : Type} [Field K] [NumberField K]
  [IsCyclotomicExtension {p} ℚ K] {ζ : K}

theorem integralPowerCoordinates (hz : IsPrimitiveRoot ζ p) (x : K) (hx : IsIntegral ℤ x)
    (i : Fin (p - 1)) : IsIntegral ℤ ((shiftedRationalBasis hz).repr x i) := by
  let z : 𝓞 K := ⟨x, hx⟩
  let c := (shiftedIntegralBasis hz).repr z
  have expansion := congrArg (algebraMap (𝓞 K) K) ((shiftedIntegralBasis hz).sum_repr z)
  simp only [map_sum, map_zsmul] at expansion
  have eq : x = ∑ j, (c j : ℚ) • shiftedRationalBasis hz j := by
    calc x = ∑ j, c j • (shiftedIntegralBasis hz j : K) := expansion.symm
         _ = _ := ?_
    apply Finset.sum_congr rfl
    intro j _
    simp [shiftedRationalBasis_apply, Algebra.smul_def, shiftedIntegralBasis_apply]
  rw [eq]
  rw [congrFun ((shiftedRationalBasis hz).repr_sum_self fun j => (c j : ℚ)) i]
  exact isIntegral_intCast _

private def expIndex (a : ZMod p) (ha : a ≠ 0) : Fin (p-1) :=
  ⟨a.val-1, by
    have lt := a.val_lt
    have pos : 0 < a.val := by simpa [Nat.pos_iff_ne_zero] using ha
    omega⟩

private theorem readPeriod (hz : IsPrimitiveRoot ζ p) (s : Finset (ZMod p)) (nozero : 0 ∉ s)
    (a : ZMod p) (ha : a ≠ 0) :
    (shiftedRationalBasis hz).repr (period ζ s) (expIndex a ha) = if a ∈ s then 1 else 0 := by
  unfold period
  rw [map_sum, Finsupp.finsetSum_apply]
  have eval (t : ZMod p) (ht : t ∈ s) :
      (shiftedRationalBasis hz).repr (ζ ^ t.val) (expIndex a ha) = if t = a then 1 else 0 := by
    have nt : t ≠ 0 := fun eq => nozero (eq ▸ ht)
    have pos : 0 < t.val := by simpa [Nat.pos_iff_ne_zero] using nt
    have basis : shiftedRationalBasis hz (expIndex t nt) = ζ ^ t.val := by
      rw [shiftedRationalBasis_apply]
      congr 1
      exact Nat.sub_add_cancel pos
    have inj : expIndex t nt = expIndex a ha ↔ t = a := by
      constructor
      · intro eq
        have veq := congrArg Fin.val eq
        have apos : 0 < a.val := by simpa [Nat.pos_iff_ne_zero] using ha
        apply ZMod.val_injective
        change t.val-1 = a.val-1 at veq
        omega
      · rintro rfl
        rfl
    rw [← basis, Basis.repr_self, Finsupp.single_apply]
    simp only [inj]
  rw [Finset.sum_congr rfl eval]
  simp

/-- The rational coordinates of an algebraic integer in a period presentation
are integers. The proof reads one full-field power coordinate from each coset. -/
theorem integralPeriodCoordinates (hz : IsPrimitiveRoot ζ p) {n : ℕ}
    {F : IntermediateField ℚ K} {b : Basis (Fin n) ℚ F} {A : Fin n → Finset (ZMod p)}
    (pres : IsPeriodPresentation ζ F b A) (x : F) (hx : IsIntegral ℤ x) (i : Fin n) :
    IsIntegral ℤ (b.repr x i) := by
  obtain ⟨⟨H, cosets⟩, partition, _, lifts⟩ := pres
  have nozero (j : Fin n) : 0 ∉ A j := by
    obtain ⟨r, hr⟩ := cosets j
    intro mem
    obtain ⟨h, eq⟩ := (hr 0).mp mem
    exact (mul_ne_zero r.ne_zero (h : (ZMod p)ˣ).ne_zero) eq.symm
  obtain ⟨r, hr⟩ := cosets i
  let a : ZMod p := r
  have ha : a ≠ 0 := r.ne_zero
  have ai : a ∈ A i := (hr a).mpr ⟨1, by simp [a]⟩
  have occurs (j : Fin n) : a ∈ A j ↔ j = i :=
    ⟨fun hj => (partition a ha).unique hj ai, fun e => e ▸ ai⟩
  have exp := congrArg F.val.toLinearMap (b.sum_repr x)
  simp only [map_sum, map_smul] at exp
  change ∑ j, (b.repr x j) • (b j : K) = (x : K) at exp
  simp_rw [lifts] at exp
  have integral := integralPowerCoordinates hz (x : K) (hx.algebraMap (B := K)) (expIndex a ha)
  rw [← exp] at integral
  simpa [Finsupp.finsetSum_apply, readPeriod hz _ (nozero _) a ha, occurs, mul_ite] using integral

/-- Precisely the algebraic integers have a unique integer expansion in a
presented period basis. -/
theorem periodIntegralExpansion (hz : IsPrimitiveRoot ζ p) {n : ℕ}
    {F : IntermediateField ℚ K} {b : Basis (Fin n) ℚ F} {A : Fin n → Finset (ZMod p)}
    (pres : IsPeriodPresentation ζ F b A) (x : F) :
    IsIntegral ℤ x ↔ ∃! c : Fin n → ℤ, ∑ j, (c j : ℚ) • b j = x := by
  constructor
  · intro hx
    have ints (j : Fin n) : ∃ m : ℤ, (m : ℚ) = b.repr x j :=
      IsIntegrallyClosed.isIntegral_iff.mp (integralPeriodCoordinates hz pres x hx j)
    choose c hc using ints
    refine ⟨c, ?_, ?_⟩
    · simpa only [hc] using b.sum_repr x
    · intro d hd
      funext j
      have h := congrFun (b.repr_sum_self fun t => (d t : ℚ)) j
      rw [hd] at h
      exact_mod_cast h.symm.trans (hc j).symm
  · rintro ⟨c, rfl, _⟩
    apply IsIntegral.sum
    intro j _
    have bj : IsIntegral ℤ (b j) := by
      apply (isIntegral_algebraMap_iff (B := K)).mp
      change IsIntegral ℤ (b j : K)
      rw [pres.2.2.2 j]
      exact IsIntegral.sum _ fun a _ => (hz.isIntegral hp.out.pos).pow a.val
    rw [Algebra.smul_def, map_intCast]
    exact (isIntegral_intCast _).mul bj

end PrimeFiltration
