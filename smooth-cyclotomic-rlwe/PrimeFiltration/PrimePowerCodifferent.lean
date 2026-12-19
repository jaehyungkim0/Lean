import PrimeFiltration.PrimePowerConductor
import QL.NumberField.Ideal.Codifferent
import QL.P01.Sampler.Integral

namespace PrimeFiltration

open QL NumberField Module

/-- The normalized trace dual of the integers is cleared by the base
prime. This bound is independent of the conductor exponent. -/
theorem primePowerSharpIntegral {p a : ℕ} [Fact p.Prime]
    {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {p ^ (a + 1)} ℚ K]
    {ζ : K} (odd : p ≠ 2) (root : IsPrimitiveRoot ζ (p ^ (a + 1)))
    (F : IntermediateField ℚ K) {x : F} (hx : x ∈ sharp F) :
    IsIntegral ℤ ((p : F) * x) := by
  obtain ⟨n, θ, cells, pres, _, cleared⟩ :=
    primePower_exists_periodPresentation_with_smallDual odd root F
  obtain ⟨B, hB⟩ := pres.2.1
  let N := finrank ℚ F
  have nz : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  choose c hc using fun i : Fin n =>
    QL.mem_sharp.mp hx (θ i) (hB i ▸ (B i).2)
  have repr (i : Fin n) : θ.traceDual.repr x i = (c i : ℚ) * N := by
    rw [Basis.traceDual_repr_apply, Algebra.traceForm_apply]
    have eq := hc i
    rw [tr_apply, div_eq_iff nz] at eq
    exact eq
  rw [← θ.traceDual.sum_repr x, Finset.mul_sum]
  apply IsIntegral.sum
  intro i _
  rw [repr, Algebra.smul_def, map_mul, map_intCast, map_natCast]
  have hk := (cleared i).zsmul (c i)
  rw [zsmul_eq_mul, nsmul_eq_mul, Nat.cast_mul] at hk
  convert hk using 1
  ring

/-- Multiplication by the base prime sends the normalized trace-dual
enlargement of any module back into that module. -/
theorem primePowerSmul_mem_of_mem_sharpMod {p a : ℕ} [Fact p.Prime]
    {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {p ^ (a + 1)} ℚ K]
    {ζ : K} (odd : p ≠ 2) (root : IsPrimitiveRoot ζ (p ^ (a + 1)))
    (F : IntermediateField ℚ K) {ι : Type} {X : Submodule (𝓞 F) (ι → F)}
    {x : ι → F} (hx : x ∈ sharpMod X) : (p : F) • x ∈ X := by
  refine sharpMod_induction (p := fun y => (p : F) • y ∈ X) (fun a ha y hy => ?_)
    (by simp) (fun y z hy hz => by rw [smul_add]; exact add_mem hy hz) hx
  rw [smul_smul]
  let b : 𝓞 F := ⟨(p : F) * a, primePowerSharpIntegral odd root F ha⟩
  exact X.smul_mem b hy

open scoped Classical

/-- The denominator of the normalized trace on the integers is the
size of the zero-residue period block. -/
theorem primePowerTraceDenominator_spec {p a n : ℕ} [hp : Fact p.Prime]
    {F : Type} [Field F] [NumberField F] {θ : Basis (Fin n) ℚ F}
    (D : PrimePowerRealTraceData p a θ) (B : Basis (Fin n) ℤ (𝓞 F))
    (hB : ∀ i, (B i : F) = θ i) :
    let t := (Finset.univ.filter (fun i => D.label i = {0})).card
    0 < t ∧ t ∣ p - 1 ∧ ∀ x : 𝓞 F, IsIntegral ℤ ((t : ℚ) * tr (x : F)) := by
  intro t
  let r : ℚ := p ^ D.precedingExponent
  let h : ℚ := D.relativeDegree
  have rp : 0 < r := by dsimp [r]; positivity
  have hpR : (0 : ℚ) < p := by positivity
  have hpos : 0 < h := by
    dsimp [h]
    exact_mod_cast (zero_lt_two.trans_le D.relativeDegree_two_le)
  have dim : (finrank ℚ F : ℚ) * h = r * (p - 1) := by
    have eq := congrArg (Nat.cast : ℕ → ℚ) D.degree_eq
    simpa [r, h, Nat.cast_sub hp.out.one_lt.le] using eq
  have eq : h * t = p - 1 := (primePowerGramBlock_zero_sum θ D.label {0} r p h
    rp hpR dim D.trace_eq D.gram_eq).1
  have tpos : 0 < t := by
    by_contra hz
    have e : t = 0 := Nat.eq_zero_of_not_pos hz
    rw [e, Nat.cast_zero, mul_zero, eq_comm, sub_eq_zero] at eq
    have pp : 1 < (p : ℚ) := by exact_mod_cast hp.out.one_lt
    exact pp.ne' eq
  have n_eq : (finrank ℚ F : ℚ) = r * t := by
    apply mul_right_cancel₀ hpos.ne'
    rw [dim, mul_assoc, mul_comm (t : ℚ), eq]
  have dvd : t ∣ p - 1 := by
    refine ⟨D.relativeDegree, ?_⟩
    rw [Nat.mul_comm]
    have et : ((p - 1 : ℕ) : ℚ) = (D.relativeDegree : ℚ) * t := by
      rw [Nat.cast_sub hp.out.one_lt.le]
      exact eq.symm
    exact_mod_cast et
  refine ⟨tpos, dvd, fun x => ?_⟩
  have coord (i : Fin n) : IsIntegral ℤ ((t : ℚ) * tr (B i : F)) := by
    rw [hB, tr_apply, D.trace_eq, n_eq]
    by_cases hi : D.label i = {0}
    · rw [ite_eq_left hi]
      have value : (t : ℚ) * (-r / (r * t)) = -1 := by
        field_simp [rp.ne', (Nat.cast_pos.mpr tpos : (0 : ℚ) < t).ne']
      rw [value]
      exact isIntegral_one.neg
    · rw [ite_eq_right hi, zero_div, mul_zero]
      exact isIntegral_zero
  have expansion := congrArg (fun z : 𝓞 F => ((z : F))) (B.sum_repr x)
  change _ = (x : F) at expansion
  rw [← expansion]
  simp only [map_sum, Finset.mul_sum, zsmul_eq_mul]
  apply IsIntegral.sum
  intro i _
  rw [map_mul, map_intCast, ← zsmul_eq_mul, map_zsmul, zsmul_eq_mul, mul_left_comm]
  exact (isIntegral_intCast _).mul (coord i)

/-- Every totally real intermediate field has the bounded trace
denominator used to scale the sampler. -/
theorem primePower_existsTraceDenominator {p a : ℕ} [hp : Fact p.Prime]
    {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {p ^ (a + 1)} ℚ K]
    {ζ : K} (odd : 2 < p) (root : IsPrimitiveRoot ζ (p ^ (a + 1)))
    (F : IntermediateField ℚ K) [IsTotallyReal F] :
    ∃ t : ℕ, 0 < t ∧ t ∣ p - 1 ∧
      ∀ x : 𝓞 F, IsIntegral ℤ ((t : ℚ) * tr (x : F)) := by
  obtain ⟨n, θ, cells, pres, _, ⟨D⟩⟩ := primePower_exists_realTracePresentation odd root F
  obtain ⟨B, hB⟩ := pres.2.1
  exact ⟨_, primePowerTraceDenominator_spec D B hB⟩

end PrimeFiltration
