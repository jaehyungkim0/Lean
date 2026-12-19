import PrimeFiltration.PrimePowerConductor
import PrimeFiltration.PrimePowerGaussian
import QL.NumberField.Place.Above

namespace PrimeFiltration

open QL Module NumberField Matrix
open scoped Classical

private noncomputable def primePowerUnitCoords {m : ℕ} (active : Fin m → Prop) :
    (Fin (m + 1) → ℤ) ≃ₗ[ℤ] (Fin (m + 1) → ℤ) := by
  let f (x : Fin (m + 1) → ℤ) : Fin (m + 1) → ℤ := Fin.cons (-x 0)
    (fun i => x i.succ - if active i then x 0 else 0)
  have invol : Function.Involutive f := by
    intro x
    funext i
    cases i using Fin.cases with
    | zero => simp [f]
    | succ i => by_cases h : active i <;> simp [f, h]
  refine
    { toFun := f
      invFun := f
      left_inv := invol
      right_inv := invol
      map_add' := ?_
      map_smul' := ?_ }
  · intro x y
    funext i
    cases i using Fin.cases with
    | zero => simp [f, add_comm]
    | succ i =>
      by_cases h : active i
      · simp [f, h]
        omega
      · simp [f, h]
  · intro r x
    funext i
    cases i using Fin.cases with
    | zero => simp [f]
    | succ i => by_cases h : active i <;> simp [f, h, mul_sub]

private theorem primePower_basis_replace_head {m : ℕ} {F : Type} [Field F] [NumberField F]
    (B : Basis (Fin (m + 1)) ℤ (𝓞 F)) (active : Fin (m + 1) → Prop)
    (first : active 0) (unit : ∑ i ∈ Finset.univ.filter active, B i = -1) :
    ∃ C : Basis (Fin (m + 1)) ℤ (𝓞 F), C 0 = 1 ∧ ∀ i : Fin m, C i.succ = B i.succ := by
  let e := primePowerUnitCoords (fun i : Fin m => active i.succ)
  let C := Basis.ofEquivFun (B.equivFun.trans e)
  have one (i : Fin (m + 1)) :
      B.equivFun 1 i = if active i then -1 else 0 := by
    have eq := congrArg (fun x : 𝓞 F => B.equivFun x i) unit
    simp only [map_sum, map_neg, Pi.neg_apply, Basis.equivFun_apply, Basis.repr_self,
      Finset.sum_apply, Finsupp.single_apply, Finset.sum_ite_eq', Finset.mem_filter,
      Finset.mem_univ, true_and] at eq
    change (if active i then (1 : ℤ) else 0) = -B.equivFun 1 i at eq
    by_cases ha : active i <;> simp only [ha, ite_true, ite_false] at eq ⊢ <;> omega
  refine ⟨C, ?_, fun i => ?_⟩
  · rw [Basis.coe_ofEquivFun]
    apply (B.equivFun.trans e).injective
    rw [LinearEquiv.apply_symm_apply]
    funext i
    change (Pi.single 0 (1 : ℤ) : Fin (m + 1) → ℤ) i = e (B.equivFun 1) i
    cases i using Fin.cases with
    | zero =>
      change (Pi.single 0 (1 : ℤ) : Fin (m + 1) → ℤ) 0 = -B.equivFun 1 0
      simp [one, first]
    | succ i =>
      change (Pi.single 0 (1 : ℤ) : Fin (m + 1) → ℤ) i.succ =
        B.equivFun 1 i.succ - if active i.succ then B.equivFun 1 0 else 0
      simp [one, first, Fin.succ_ne_zero]
  · rw [Basis.coe_ofEquivFun]
    apply (B.equivFun.trans e).injective
    rw [LinearEquiv.apply_symm_apply]
    funext j
    change (Pi.single i.succ (1 : ℤ) : Fin (m + 1) → ℤ) j = e (B.equivFun (B i.succ)) j
    cases j using Fin.cases <;> simp [e, primePowerUnitCoords, Basis.equivFun_apply,
      Basis.repr_self, Finsupp.single_apply, Ne.symm (Fin.succ_ne_zero i),
      Pi.single_apply, eq_comm]

/-- The Gram matrix in integral coordinates uses the field trace divided
by the field degree. -/
noncomputable def primePowerNormalizedGram {n : ℕ} {F : Type} [Field F] [NumberField F]
    (B : Basis (Fin n) ℤ (𝓞 F)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => (Algebra.trace ℚ F ((B i : F) * (B j : F)) : ℝ) / finrank ℚ F

/-- There is an integral basis of every totally real intermediate field
in which the normalized trace Gram matrix has all pivots at least one.
The initial vector of that basis is the field element `1`. -/
theorem primePower_exists_unitGaussianBasis {p a : ℕ} [hp : Fact p.Prime]
    {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {p ^ (a + 1)} ℚ K]
    {ζ : K} (odd : 2 < p) (root : IsPrimitiveRoot ζ (p ^ (a + 1)))
    (F : IntermediateField ℚ K) [IsTotallyReal F] :
    ∃ (m : ℕ) (B : Basis (Fin (m + 1)) ℤ (𝓞 F)), B 0 = 1 ∧
      ∀ i, 1 ≤ gsSq (primePowerNormalizedGram B) i := by
  obtain ⟨n, θ, cells, pres, _, ⟨D⟩⟩ := primePower_exists_realTracePresentation odd root F
  have fn : finrank ℚ F = n := by simpa using finrank_eq_card_basis θ
  have npos : 0 < n := fn ▸ Module.finrank_pos
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero npos.ne'
  obtain ⟨B, hB⟩ := pres.2.1
  let r : ℚ := p ^ D.precedingExponent
  let h : ℚ := D.relativeDegree
  have rp : 0 < r := by dsimp [r]; positivity
  have pp : (0 : ℚ) < p := by positivity
  have degree : (finrank ℚ F : ℚ) * h = r * (p - 1) := by
    have eq := congrArg (Nat.cast : ℕ → ℚ) D.degree_eq
    simpa [r, h, Nat.cast_sub hp.out.one_lt.le] using eq
  have firstBlock := primePowerGramBlock_zero_sum θ D.label {0} r p h rp pp degree D.trace_eq D.gram_eq
  obtain ⟨i₀, hi₀⟩ : ∃ i, D.label i = {0} := by
    by_contra no
    push Not at no
    have := firstBlock.2
    simp [no] at this
  let σ := Equiv.swap 0 i₀
  let β := θ.reindex σ
  let A := B.reindex σ
  let ℓ i := D.label (σ.symm i)
  have base : ℓ 0 = {0} := by simpa [ℓ, σ] using hi₀
  have hA i : (A i : F) = β i := by simpa [A, β] using hB (σ.symm i)
  have single (i : Fin (m + 1)) :
      Algebra.trace ℚ F (β i) = if ℓ i = {0} then -r else 0 := by
    simpa [β, ℓ, r] using D.trace_eq (σ.symm i)
  have gram (i j : Fin (m + 1)) :
      Algebra.trace ℚ F (β i * β j) = r * ((if i = j then (p : ℚ) else 0) -
        if ℓ i = ℓ j then (if ℓ i = {0} then h else 1) else 0) := by
    simpa [β, ℓ, r, h] using D.gram_eq (σ.symm i) (σ.symm j)
  obtain ⟨size0, unit⟩ := primePowerGramBlock_zero_sum β ℓ {0} r p h rp pp degree single gram
  have unitA : ∑ i ∈ Finset.univ.filter (fun i => ℓ i = {0}), A i = -1 := by
    apply RingOfIntegers.coe_injective
    rw [map_sum]
    change (∑ i ∈ Finset.univ.filter (fun i => ℓ i = {0}), (A i : F)) = -(1 : F)
    simp_rw [hA]
    convert unit using 1
    congr 1
  obtain ⟨C, c0, tail⟩ := primePower_basis_replace_head A (fun i => ℓ i = {0}) base unitA
  refine ⟨m, C, c0, ?_⟩
  let t : ℝ := (finrank ℚ F : ℝ) / (r : ℝ)
  have rd : (0 : ℝ) < r := by exact_mod_cast rp
  have fnp : (0 : ℝ) < (finrank ℚ F : ℝ) := by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := F))
  have tp : 0 < t := div_pos fnp rd
  have rel : (h : ℝ) * t = p - 1 := by
    have eq : (finrank ℚ F : ℝ) * (h : ℝ) = (r : ℝ) * ((p : ℝ) - 1) := by exact_mod_cast degree
    dsimp [t]
    rw [← mul_div_assoc, div_eq_iff rd.ne', mul_comm (h : ℝ), eq, mul_comm]
  have h2 : (2 : ℝ) ≤ h := by
    dsimp [h]
    exact_mod_cast D.relativeDegree_two_le
  have scale : (2 : ℝ) ≤ p / t := by
    apply (le_div_iff₀ tp).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr h2) tp.le, rel]
  have size (l : Set ℕ) :
      ((Finset.univ.filter (fun i : Fin m => ℓ i.succ = l)).card : ℝ) + 1 ≤
        if l = {0} then t else p := by
    have splitCard : ((Finset.univ.filter (fun i => ℓ i = l)).card : ℝ) =
        (if l = {0} then 1 else 0) +
          ((Finset.univ.filter (fun i : Fin m => ℓ i.succ = l)).card : ℝ) := by
      have cardEq {d : ℕ} (z : Finset (Fin d)) : (z.card : ℝ) = ∑ _ ∈ z, (1 : ℝ) := by simp
      simp only [cardEq, Finset.sum_filter]
      rw [Fin.sum_univ_succ, base]
      simp only [eq_comm]
    by_cases eq : l = {0}
    · subst l
      have hz : (h : ℝ) * ((Finset.univ.filter (fun i => ℓ i = {0})).card : ℝ) = p - 1 := by
        exact_mod_cast size0
      have hc : ((Finset.univ.filter (fun i => ℓ i = {0})).card : ℝ) = t :=
        mul_left_cancel₀ (by linarith : (h : ℝ) ≠ 0) (hz.trans rel.symm)
      rw [splitCard] at hc
      simpa only [ite_true, add_comm] using hc.le
    · by_cases non : ∃ i, ℓ i = l
      · have bound := primePowerGramBlock_card_bound β ℓ r p rp
          (fun z => if z = {0} then h else 1) gram l non
        simp only [ite_eq_right eq, one_mul] at bound
        have nat : (Finset.univ.filter (fun i => ℓ i = l)).card < p := by exact_mod_cast bound
        have boundReal : ((Finset.univ.filter (fun i => ℓ i = l)).card : ℝ) + 1 ≤ p := by
          exact_mod_cast nat
        rw [splitCard] at boundReal
        simpa [eq] using boundReal
      · push Not at non
        simpa [eq, non] using (show (1 : ℝ) ≤ p by exact_mod_cast hp.out.one_lt.le)
  let S := primePowerNormalizedGram C
  have pivot0 : S 0 0 = 1 := by
    change (Algebra.trace ℚ F ((C 0 : F) * (C 0 : F)) : ℝ) / _ = _
    rw [c0, show ((1 : 𝓞 F) : F) = 1 from rfl, one_mul, ← map_one (algebraMap ℚ F),
      Algebra.trace_algebraMap]
    simp [fnp.ne']
  have left (i : Fin m) : S 0 i.succ = if ℓ i.succ = {0} then -1 / t else 0 := by
    change (Algebra.trace ℚ F ((C 0 : F) * (C i.succ : F)) : ℝ) / _ = _
    rw [c0, show ((1 : 𝓞 F) : F) = 1 from rfl, one_mul, tail, hA, single]
    dsimp [t]
    by_cases eq : ℓ i.succ = {0}
    · simp [eq]
      field_simp
    · simp [eq]
  have right (i : Fin m) : S i.succ 0 = if ℓ i.succ = {0} then -1 / t else 0 := by
    change (Algebra.trace ℚ F ((C i.succ : F) * (C 0 : F)) : ℝ) / _ = _
    rw [mul_comm]
    exact left i
  have rest (i j : Fin m) : S i.succ j.succ =
      ((if i = j then (p : ℝ) else 0) -
        if ℓ i.succ = ℓ j.succ then (if ℓ i.succ = {0} then (h : ℝ) else 1) else 0) / t := by
    change (Algebra.trace ℚ F ((C i.succ : F) * (C j.succ : F)) : ℝ) / _ = _
    rw [tail, tail, hA, hA, gram]
    push_cast
    simp only [Fin.succ_inj, apply_ite (fun x : ℚ => (x : ℝ)), Rat.cast_natCast, Rat.cast_zero, Rat.cast_one]
    dsimp [t]
    ring
  exact primePower_gsSq_ge_of_unit_blocks S (ℓ ∘ Fin.succ) {0} p h t tp scale rel
    pivot0 left right rest size

/-- Shifted Gaussian mass on the actual integer ring in the normalized
canonical embedding. The shift is arbitrary in the real place space. -/
theorem primePower_shiftedGaussianMass {p a : ℕ} [Fact p.Prime]
    {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {p ^ (a + 1)} ℚ K]
    {ζ : K} (odd : 2 < p) (root : IsPrimitiveRoot ζ (p ^ (a + 1)))
    (F : IntermediateField ℚ K) [IsTotallyReal F] {s : ℝ} (hs : 1 ≤ s)
    (u : Place F → ℝ) :
    let q := fun z : 𝓞 F =>
      (∑ v : Place F, (v (z : F) - u v) ^ 2) / ((finrank ℚ F : ℝ) * s ^ 2)
    GaussSummable q ∧ gaussianSum q ≤ (2 * s) ^ finrank ℚ F := by
  intro q
  obtain ⟨m, B, _, pivots⟩ := primePower_exists_unitGaussianBasis odd root F
  let V : Matrix (Place F) (Fin (m + 1)) ℝ := Matrix.of fun v i => v (B i : F)
  let S := primePowerNormalizedGram B
  let N : ℝ := finrank ℚ F
  let L := Matrix.toLin' V
  have npos : 0 < N := by
    dsimp [N]
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := F))
  have dim : finrank ℚ F = m + 1 := by
    simpa using finrank_eq_card_basis (B.localizationLocalization ℚ (nonZeroDivisors ℤ) F)
  have symm : S.IsSymm := by
    apply Matrix.ext
    intro i j
    change (Algebra.trace ℚ F ((B j : F) * (B i : F)) : ℝ) / N =
      (Algebra.trace ℚ F ((B i : F) * (B j : F)) : ℝ) / N
    rw [mul_comm]
  have pos := posDef_of_gsSq_pos symm (fun i => zero_lt_one.trans_le (pivots i))
  have gram : Vᵀ * V = N • S := by
    ext i j
    change (∑ v : Place F, v (B i : F) * v (B j : F)) =
      N * ((Algebra.trace ℚ F ((B i : F) * (B j : F)) : ℝ) / N)
    simp only [← map_mul, ← QL.trace_eq_sum]
    field_simp
  have quadEq (y : Fin (m + 1) → ℝ) :
      (∑ v : Place F, (L y v) ^ 2) = N * quad S y := by
    calc
      _ = quad 1 (V *ᵥ y) := by simp [quad_one, L, Matrix.toLin'_apply, dotProduct, pow_two]
      _ = quad (Vᵀ * V) y := by
        simpa only [Matrix.mul_one] using (quad_conj V 1 y).symm
      _ = _ := by rw [gram]; simp [quad_apply, smul_mulVec, dotProduct_smul, smul_eq_mul]
  have inj : Function.Injective L := by
    apply LinearMap.ker_eq_bot.mp
    apply le_antisymm _ bot_le
    intro y hz
    rw [LinearMap.mem_ker] at hz
    change y = 0
    by_contra non
    have key := quadEq y
    rw [hz] at key
    simp only [Pi.zero_apply, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero] at key
    exact (mul_pos npos (pos.quad_pos non)).ne' key.symm
  have finrank_eq : finrank ℝ (Fin (m + 1) → ℝ) = finrank ℝ (Place F → ℝ) := by
    simp [Module.finrank_fintype_fun_eq_card, QL.card_place, dim]
  obtain ⟨w, hw⟩ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank finrank_eq).mp inj u
  have eval (z : Fin (m + 1) → ℤ) (v : Place F) :
      L (fun i => (z i : ℝ)) v = v ((B.equivFun.symm z : 𝓞 F) : F) := by
    rw [Basis.equivFun_symm_apply]
    simp only [L, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, V, Matrix.of_apply,
      map_sum, zsmul_eq_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_mul, map_intCast, map_mul, map_intCast, mul_comm]
  have term (z : Fin (m + 1) → ℤ) :
      quad ((s ^ 2)⁻¹ • S) (fun i => (z i : ℝ) - w i) = q (B.equivFun.symm z) := by
    have point : (fun v => v ((B.equivFun.symm z : 𝓞 F) : F) - u v) =
        L (fun i => (z i : ℝ) - w i) := by
      funext v
      rw [← eval, ← hw]
      exact (congrFun (L.map_sub (fun i => (z i : ℝ)) w) v).symm
    change _ = (∑ v : Place F, (v ((B.equivFun.symm z : 𝓞 F) : F) - u v)^2) / (N * s^2)
    rw [show (∑ v : Place F, (v ((B.equivFun.symm z : 𝓞 F) : F) - u v) ^ 2) =
      ∑ v, (L (fun i => (z i : ℝ) - w i) v) ^ 2 from congrArg (fun f => ∑ v, (f v) ^ 2) point,
      quadEq]
    simp only [quad_apply, smul_mulVec, dotProduct_smul, smul_eq_mul]
    field_simp [npos.ne', (zero_lt_one.trans_le hs).ne']
  refine ⟨?_, ?_⟩
  · apply (gaussSummable_equiv (e := B.equivFun.symm.toEquiv)).mp
    simpa only [LinearEquiv.coe_toEquiv, ← term] using
      gaussSummable_form (pos.smul (by positivity : 0 < (s ^ 2)⁻¹)) w
  · rw [← gaussianSum_equiv B.equivFun.symm.toEquiv, dim]
    simpa only [LinearEquiv.coe_toEquiv, ← term, formMass] using
      primePower_formMass_le symm pivots hs w

open scoped ENNReal

/-- Shifted Gaussian mass in the form consumed by the first-moment proof. -/
theorem primePowerIntegerShiftedMass_le {p a : ℕ} [Fact p.Prime]
    {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {p ^ (a + 1)} ℚ K]
    {ζ : K} (odd : 2 < p) (root : IsPrimitiveRoot ζ (p ^ (a + 1)))
    (F : IntermediateField ℚ K) [IsTotallyReal F] {s : ℝ} (hs : 1 ≤ s)
    (x : Place F → ℝ) :
    (∑' z : 𝓞 F, ENNReal.ofReal (Real.exp (-Real.pi * (mean fun v : Place F =>
      (x v + v (z : F))^2 / s^2)))) ≤ ENNReal.ofReal ((2*s)^finrank ℚ F) := by
  let q (z : 𝓞 F) := (∑ v : Place F, (v (z : F) - (-x) v)^2) /
    ((finrank ℚ F : ℝ) * s^2)
  have eq (z : 𝓞 F) : (mean fun v : Place F => (x v + v (z : F))^2 / s^2) = q z := by
    rw [mean, ← Finset.sum_div]
    simp only [q, Pi.neg_apply, sub_neg_eq_add, add_comm, div_div]
    rw [mul_comm]
  obtain ⟨summable, mass⟩ := primePower_shiftedGaussianMass odd root F hs (-x)
  simp only [eq]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => (Real.exp_pos _).le) summable]
  exact ENNReal.ofReal_le_ofReal mass

end PrimeFiltration
