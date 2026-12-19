import PrimeFiltration.PrimePowerPresentation
import PrimeFiltration.PrimePowerInverseEmbedding
import PrimeFiltration.PrimePowerOrbitGram
import Mathlib.RingTheory.ZMod.UnitsCyclic

namespace PrimeFiltration

open NumberField Module

variable {p a : ℕ} [hp : Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p ^ (a + 1)} ℚ K] {ζ : K}

/-- A fixing subgroup with order divisible by the base prime fixes the
intermediate field pointwise inside the previous cyclotomic level. -/
theorem primePower_le_previous_of_dvd (odd : p ≠ 2) (ha : 0 < a)
    (root : IsPrimitiveRoot ζ (p ^ (a + 1))) (F : IntermediateField ℚ K)
    (div : p ∣ Nat.card F.fixingSubgroup) :
    F ≤ IntermediateField.adjoin ℚ ({ζ ^ p} : Set K) := by
  classical
  let : NeZero (p ^ a) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  let : NeZero (p ^ (a + 1)) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  let : IsGalois ℚ K := IsCyclotomicExtension.isGalois {p ^ (a + 1)} ℚ K
  let H := F.fixingSubgroup
  let E := IntermediateField.adjoin ℚ ({ζ ^ p} : Set K)
  have lowerRoot : IsPrimitiveRoot (ζ ^ p) (p ^ a) := root.pow
    (pow_pos hp.out.pos _) (by rw [pow_succ, mul_comm])
  let : IsCyclotomicExtension {p ^ a} ℚ E :=
    lowerRoot.intermediateField_adjoin_isCyclotomicExtension ℚ
  let iso : (K ≃ₐ[ℚ] K) ≃* (ZMod (p ^ (a + 1)))ˣ :=
    IsCyclotomicExtension.autEquivPow K
      (Polynomial.cyclotomic.irreducible_rat (pow_pos hp.out.pos _))
  let : IsCyclic (ZMod (p ^ (a + 1)))ˣ :=
    ZMod.isCyclic_units_of_prime_pow p hp.out odd _
  let : IsCyclic (K ≃ₐ[ℚ] K) := isCyclic_of_surjective iso.symm iso.symm.surjective
  have sizeE : Nat.card E.fixingSubgroup = p := by
    rw [IsGalois.card_fixingSubgroup_eq_finrank]
    have tower := finrank_mul_finrank ℚ E K
    rw [IsCyclotomicExtension.Rat.finrank (p ^ a) E,
      IsCyclotomicExtension.Rat.finrank (p ^ (a + 1)) K,
      Nat.totient_prime_pow_succ hp.out, Nat.totient_prime_pow hp.out ha] at tower
    have fac : p ^ a = p ^ (a - 1) * p := by
      rw [← pow_succ, Nat.sub_add_cancel ha]
    rw [fac] at tower
    apply Nat.eq_of_mul_eq_mul_left
      (Nat.mul_pos (pow_pos hp.out.pos (a - 1)) (Nat.sub_pos_of_lt hp.out.one_lt))
    simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using tower
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' p div
  have exp : orderOf (g.1 : K ≃ₐ[ℚ] K) = p := by
    exact (orderOf_injective H.subtype Subtype.val_injective g).trans hg
  let J := Subgroup.zpowers (g.1 : K ≃ₐ[ℚ] K)
  have eq : J = E.fixingSubgroup := by
    apply IsCyclic.subgroup_eq_iff_card_eq.2
    rw [Nat.card_zpowers, exp, sizeE]
  have incl : E.fixingSubgroup ≤ F.fixingSubgroup := by
    rw [← eq]
    exact Subgroup.zpowers_le.2 g.2
  change F ≤ E
  rw [← IsGalois.fixedField_fixingSubgroup F, ← IsGalois.fixedField_fixingSubgroup E]
  exact IntermediateField.fixedField_le incl

omit [IsCyclotomicExtension {p ^ (a + 1)} ℚ K] in
theorem primePower_liftPresentation (F : IntermediateField ℚ K)
    (E : IntermediateField ℚ K) (incl : F ≤ E) (z : E)
    (hz : (z : K) = ζ ^ p)
    {n : ℕ} (θ : Basis (Fin n) ℚ (F.restrict incl))
    (cells : Fin n → Finset (ZMod (p ^ a)))
    (pres : IsPrimePowerPeriodPresentation z (F.restrict incl) θ cells) :
    IsPrimePowerPeriodPresentation ζ F (θ.map (F.restrictAlgEquiv incl).symm.toLinearEquiv)
        (fun i => (cells i).image fun x => ((p * x.val : ℕ) : ZMod (p ^ (a + 1)))) := by
  classical
  let : NeZero (p ^ a) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  let : NeZero (p ^ (a + 1)) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  let e := F.restrictAlgEquiv incl
  let f (x : ZMod (p ^ a)) : ZMod (p ^ (a + 1)) := ((p * x.val : ℕ) : ZMod (p ^ (a + 1)))
  have vf (x : ZMod (p ^ a)) : (f x).val = p * x.val := by
    apply ZMod.val_natCast_of_lt
    rw [pow_succ, Nat.mul_comm (p ^ a)]
    exact Nat.mul_lt_mul_of_pos_left x.val_lt hp.out.pos
  have inj : Function.Injective f := by
    intro x y h
    apply ZMod.val_injective (p ^ a)
    exact Nat.eq_of_mul_eq_mul_left hp.out.pos ((vf x).symm.trans (congrArg ZMod.val h |>.trans (vf y)))
  obtain ⟨hθ, ⟨B, hB⟩, disjoint⟩ := pres
  let eInt := RingOfIntegers.mapRingEquiv e.symm.toRingEquiv
  refine ⟨?_, ⟨B.map eInt.toAddEquiv.toIntLinearEquiv, ?_⟩, ?_⟩
  · intro i
    rw [Basis.map_apply]
    have coe_back (x : F.restrict incl) : (↑(e.symm x) : K) = ((x : E) : K) := by
      obtain ⟨y, rfl⟩ := e.surjective x
      rw [e.symm_apply_apply]
      rfl
    change (e.symm (θ i) : K) = _
    rw [coe_back, hθ]
    unfold period
    change (algebraMap E K) (∑ x ∈ cells i, z ^ x.val) = _
    rw [map_sum, Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro x _
      rw [map_pow, IntermediateField.algebraMap_apply, hz, vf, pow_mul]
    · exact fun _ _ _ _ h => inj h
  · intro i
    rw [Basis.map_apply, Basis.map_apply]
    exact congrArg e.symm (hB i)
  · intro i j h
    rw [Finset.disjoint_left]
    intro x hi hj
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨v, hv, ev⟩ := Finset.mem_image.mp hj
    rw [inj ev] at hv
    exact Finset.disjoint_left.mp (disjoint h) hu hv


theorem primePower_liftMissing {n : ℕ} {cells : Fin n → Finset (ZMod (p ^ (a + 1)))}
    (missing : PrimePowerMissingFibers cells) :
    PrimePowerMissingFibers (p := p) (a := a + 1)
      (fun i => (cells i).image fun x => ((p * x.val : ℕ) : ZMod (p ^ (a + 1 + 1)))) := by
  classical
  let : NeZero (p ^ a) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  let : NeZero (p ^ (a + 1)) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  let : NeZero (p ^ (a + 1 + 1)) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  let f (x : ZMod (p ^ (a + 1))) : ZMod (p ^ (a + 1 + 1)) := ((p * x.val : ℕ) : ZMod _)
  let red := ZMod.castHom (Nat.pow_dvd_pow p (Nat.le_succ a)) (ZMod (p ^ a))
  let red' := ZMod.castHom (Nat.pow_dvd_pow p (Nat.le_succ (a + 1))) (ZMod (p ^ (a + 1)))
  have fv (x : ZMod (p ^ (a + 1))) : (f x).val = p * x.val := by
    apply ZMod.val_natCast_of_lt
    exact (pow_succ' p (a + 1)).symm ▸ Nat.mul_lt_mul_of_pos_left x.val_lt hp.out.pos
  have inj : Function.Injective f := by
    intro x y eq
    apply ZMod.val_injective _
    exact Nat.eq_of_mul_eq_mul_left hp.out.pos ((fv x).symm.trans (congrArg ZMod.val eq |>.trans (fv y)))
  have modval (x : ZMod (p ^ (a + 1))) : (red x).val = x.val % p ^ a := by
    conv_lhs => rw [← ZMod.natCast_zmod_val x, map_natCast]
    exact ZMod.val_natCast _ _
  intro x
  by_cases hx : x ∈ Set.range f
  · obtain ⟨u, rfl⟩ := hx
    obtain ⟨v, same, notmem⟩ := missing u
    refine ⟨f v, ?_, ?_⟩
    · apply ZMod.val_injective (p ^ (a + 1))
      have eval (z : ZMod (p ^ (a + 1))) : (red' (f z)).val = p * (red z).val := by
        change (red' ((p * z.val : ℕ) : ZMod (p ^ (a + 1 + 1)))).val = _
        rw [map_natCast, ZMod.val_natCast, modval]
        conv_lhs => arg 2; rw [pow_succ']
        exact Nat.mul_mod_mul_left _ _ _
      change (red' (f u)).val = (red' (f v)).val
      rw [eval, eval, show red u = red v from same]
    · intro j mem
      obtain ⟨w, hw, eq⟩ := Finset.mem_image.mp mem
      exact notmem j (inj eq ▸ hw)
  · refine ⟨x, rfl, ?_⟩
    intro j mem
    obtain ⟨w, _, eq⟩ := Finset.mem_image.mp mem
    exact hx ⟨w, eq⟩

theorem traceDual_map {L L' : Type} [Field L] [Field L']
    [NumberField L] [NumberField L'] {n : ℕ}
    (θ : Basis (Fin n) ℚ L) (e : L ≃ₐ[ℚ] L') (i : Fin n) :
    (θ.map e.toLinearEquiv).traceDual i = e (θ.traceDual i) := by
  apply (θ.map e.toLinearEquiv).traceDual.repr.injective
  ext j
  rw [Basis.traceDual_repr_apply, Basis.traceDual_repr_apply, Algebra.traceForm_apply,
    Algebra.traceForm_apply, Basis.trace_traceDual_mul, Basis.map_apply]
  change (if j = i then (1 : ℚ) else 0) =
    Algebra.trace ℚ L' (e (θ.traceDual i) * e (θ j))
  rw [← map_mul, Algebra.trace_eq_of_algEquiv, Basis.trace_traceDual_mul]

private theorem primePower_tame_smallDual
    (root : IsPrimitiveRoot ζ (p ^ (a + 1))) (F : IntermediateField ℚ K)
    (tame : ¬p ∣ Nat.card F.fixingSubgroup) {n : ℕ} (θ : Basis (Fin n) ℚ F)
    (cells : Fin n → Finset (ZMod (p ^ (a + 1))))
    (pres : IsPrimePowerPeriodPresentation ζ F θ cells) (missing : PrimePowerMissingFibers cells)
    (i : Fin n) : IsIntegral ℤ ((p * finrank ℚ F) • θ.traceDual i) := by
  let : NeZero (p ^ (a + 1)) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  let : IsGalois ℚ K := IsCyclotomicExtension.isGalois {p ^ (a + 1)} ℚ K
  have tower : finrank ℚ F * Nat.card F.fixingSubgroup = p ^ a * (p - 1) := by
    rw [IsGalois.card_fixingSubgroup_eq_finrank, finrank_mul_finrank,
      IsCyclotomicExtension.Rat.finrank (p ^ (a + 1)) K, Nat.totient_prime_pow_succ hp.out]
  have cop := (hp.out.coprime_iff_not_dvd.mpr tame).pow_left a
  obtain ⟨t, ht⟩ : p ^ a ∣ finrank ℚ F :=
    cop.dvd_of_dvd_mul_right (tower.symm ▸ dvd_mul_right _ _)
  have scale : p * finrank ℚ F = t * p ^ (a + 1) := by rw [ht, pow_succ]; ac_rfl
  rw [scale, ← smul_smul]
  exact (primePower_scaledTraceDual_integral root F θ cells pres missing i).nsmul t

private theorem primePower_tamePresentation_smallDual
    (root : IsPrimitiveRoot ζ (p ^ (a + 1))) (F : IntermediateField ℚ K)
    (tame : ¬p ∣ Nat.card F.fixingSubgroup) :
    ∃ (n : ℕ) (θ : Basis (Fin n) ℚ F) (cells : Fin n → Finset (ZMod (p ^ (a + 1)))),
      IsPrimePowerPeriodPresentation ζ F θ cells ∧ PrimePowerMissingFibers cells ∧
        ∀ i, IsIntegral ℤ ((p * finrank ℚ F) • θ.traceDual i) := by
  obtain ⟨n, θ, cells, pres, missing⟩ := primePower_exists_tamePresentation root F tame
  exact ⟨n, θ, cells, pres, missing, primePower_tame_smallDual root F tame θ cells pres missing⟩

/-- Every intermediate field at an odd prime-power conductor has the
period presentation, with cells embedded from its first tame level. -/
theorem primePower_exists_periodPresentation_with_smallDual (odd : p ≠ 2)
    (root : IsPrimitiveRoot ζ (p ^ (a + 1))) (F : IntermediateField ℚ K) :
    ∃ (n : ℕ) (θ : Basis (Fin n) ℚ F) (cells : Fin n → Finset (ZMod (p ^ (a + 1)))),
      IsPrimePowerPeriodPresentation ζ F θ cells ∧ PrimePowerMissingFibers cells ∧
        ∀ i, IsIntegral ℤ ((p * finrank ℚ F) • θ.traceDual i) := by
  classical
  induction a generalizing K with
  | zero =>
    let : NeZero (p ^ (0 + 1)) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
    let : IsGalois ℚ K := IsCyclotomicExtension.isGalois {p ^ (0 + 1)} ℚ K
    apply primePower_tamePresentation_smallDual root F
    intro h
    have dim : finrank ℚ K = p - 1 := by
      rw [IsCyclotomicExtension.Rat.finrank (p ^ (0 + 1)) K, Nat.totient_prime_pow_succ hp.out]
      simp
    have div : Nat.card F.fixingSubgroup ∣ p - 1 := by
      rw [IsGalois.card_fixingSubgroup_eq_finrank, ← dim]
      exact ⟨finrank ℚ F, (finrank_mul_finrank ℚ F K).symm.trans (Nat.mul_comm _ _)⟩
    exact (not_le_of_gt (Nat.sub_lt hp.out.pos (by decide)))
      (Nat.le_of_dvd (Nat.sub_pos_of_lt hp.out.one_lt) (h.trans div))
  | succ a ih =>
    by_cases h : p ∣ Nat.card F.fixingSubgroup
    · let E := IntermediateField.adjoin ℚ ({ζ ^ p} : Set K)
      have incl : F ≤ E := primePower_le_previous_of_dvd odd (Nat.succ_pos a) root F h
      let : NeZero (p ^ (a + 1)) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
      have lowerRoot : IsPrimitiveRoot (ζ ^ p) (p ^ (a + 1)) := root.pow
        (pow_pos hp.out.pos _) (by rw [pow_succ, mul_comm])
      let : IsCyclotomicExtension {p ^ (a + 1)} ℚ E :=
        lowerRoot.intermediateField_adjoin_isCyclotomicExtension ℚ
      let z : E := IntermediateField.AdjoinSimple.gen ℚ (ζ ^ p)
      have hz : IsPrimitiveRoot z (p ^ (a + 1)) :=
        IsPrimitiveRoot.of_map_of_injective (f := E.val) lowerRoot E.val.injective
      obtain ⟨n, θ, cells, pres, missing, dual⟩ := ih hz (F.restrict incl)
      let e := (F.restrictAlgEquiv incl).symm
      refine ⟨n, θ.map e.toLinearEquiv, _, primePower_liftPresentation F E incl z rfl θ cells pres,
        primePower_liftMissing missing, fun i => ?_⟩
      rw [traceDual_map, ← e.toLinearEquiv.finrank_eq]
      simpa only [map_nsmul] using (dual i).map e
    · exact primePower_tamePresentation_smallDual root F h

theorem primePower_exists_periodPresentation_with_missing (odd : p ≠ 2)
    (root : IsPrimitiveRoot ζ (p ^ (a + 1))) (F : IntermediateField ℚ K) :
    ∃ (n : ℕ) (θ : Basis (Fin n) ℚ F) (cells : Fin n → Finset (ZMod (p ^ (a + 1)))),
      IsPrimePowerPeriodPresentation ζ F θ cells ∧ PrimePowerMissingFibers cells := by
  obtain ⟨n, θ, cells, pres, missing, _⟩ :=
    primePower_exists_periodPresentation_with_smallDual odd root F
  exact ⟨n, θ, cells, pres, missing⟩

theorem primePower_exists_periodPresentation (odd : p ≠ 2)
    (root : IsPrimitiveRoot ζ (p ^ (a + 1))) (F : IntermediateField ℚ K) :
    ∃ (n : ℕ) (θ : Basis (Fin n) ℚ F) (cells : Fin n → Finset (ZMod (p ^ (a + 1)))),
      IsPrimePowerPeriodPresentation ζ F θ cells := by
  obtain ⟨n, θ, cells, pres, _⟩ := primePower_exists_periodPresentation_with_missing odd root F
  exact ⟨n, θ, cells, pres⟩

open scoped Classical

/-- The trace blocks are governed by the first tame conductor, even when
the written exponents use a larger ambient conductor. -/
structure PrimePowerRealTraceData {n : ℕ} {F : Type} [Field F] [NumberField F]
    (p a : ℕ) (θ : Basis (Fin n) ℚ F) where
  precedingExponent : ℕ
  exponent_le : precedingExponent ≤ a
  relativeDegree : ℕ
  relativeDegree_two_le : 2 ≤ relativeDegree
  label : Fin n → Set ℕ
  degree_eq : finrank ℚ F * relativeDegree = p ^ precedingExponent * (p - 1)
  dual_integral : ∀ i, IsIntegral ℤ ((p * finrank ℚ F) • θ.traceDual i)
  trace_eq : ∀ i, Algebra.trace ℚ F (θ i) =
    if label i = {0} then -(p ^ precedingExponent : ℚ) else 0
  gram_eq : ∀ i j, Algebra.trace ℚ F (θ i * θ j) =
    (p ^ precedingExponent : ℚ) * ((if i = j then (p : ℚ) else 0) -
      if label i = label j then (if label i = {0} then (relativeDegree : ℚ) else 1) else 0)

omit [IsCyclotomicExtension {p ^ (a + 1)} ℚ K] in
private theorem primePower_real_relativeDegree_ge_two (odd : 2 < p)
    (root : IsPrimitiveRoot ζ (p ^ (a + 1))) (F : IntermediateField ℚ K)
    [IsTotallyReal F] : 2 ≤ finrank F K := by
  by_contra non
  have h : finrank F K = 1 := by
    have pos : 0 < finrank F K := Module.finrank_pos
    omega
  obtain ⟨x, hx⟩ := (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp h).2 ζ
  let σ : K →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let w := σ.toRingHom.comp F.val.toRingHom
  have real := IsTotallyReal.complexEmbedding_isReal w
  have ev : σ ζ = (real.embedding x : ℂ) := by
    rw [← hx, IntermediateField.algebraMap_apply]
    exact (real.coe_embedding_apply x).symm
  have eq : (σ ζ) ^ (p ^ (a + 1)) = 1 := by
    rw [← map_pow, root.pow_eq_one, map_one]
  have norm := Complex.norm_eq_one_of_pow_eq_one eq (pow_ne_zero _ hp.out.ne_zero)
  rw [ev, Complex.norm_real, Real.norm_eq_abs] at norm
  have sq : (real.embedding x)^2 = 1 := by
    rcases abs_cases (real.embedding x) with ⟨h', _⟩ | ⟨h', _⟩ <;>
      rw [h'] at norm <;> nlinarith
  have pow : ζ ^ 2 = 1 := σ.injective (by
    change σ (ζ ^ 2) = σ 1
    rw [map_pow, ev, ← Complex.ofReal_pow, sq, map_one, Complex.ofReal_one])
  exact (not_le_of_gt (lt_of_lt_of_le odd (Nat.le_self_pow (Nat.succ_ne_zero a) p)))
    (Nat.le_of_dvd (by decide) ((root.pow_eq_one_iff_dvd 2).mp pow))

theorem primePower_tameRealTrace_of_orbits (odd : 2 < p)
    (root : IsPrimitiveRoot ζ (p ^ (a + 1))) (F : IntermediateField ℚ K) [IsTotallyReal F]
    (tame : ¬p ∣ Nat.card F.fixingSubgroup) {n : ℕ}
    (θ : Basis (Fin n) ℚ F) (cells : Fin n → Finset (ZMod (p ^ (a + 1))))
    (pres : IsPrimePowerPeriodPresentation ζ F θ cells)
    (missing : PrimePowerMissingFibers cells)
    (orbits : ∀ i, ∃ x : ZMod (p ^ (a + 1)), x ≠ 0 ∧
      (cells i : Set (ZMod (p ^ (a + 1)))) =
        Set.range (fun g : F.fixingSubgroup => ((root.autToPow ℚ g.1 : (ZMod _)ˣ) : ZMod _) * x)) :
    Nonempty (PrimePowerRealTraceData p a θ) := by

  let : NeZero (p ^ a) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  let : NeZero (p ^ (a + 1)) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  obtain ⟨label, single, gram⟩ := primePower_tameTrace_of_orbits root F tame θ cells pres orbits
  have tower : finrank ℚ F * finrank F K = p ^ a * (p - 1) := by
    rw [finrank_mul_finrank, IsCyclotomicExtension.Rat.finrank (p ^ (a + 1)) K,
      Nat.totient_prime_pow_succ hp.out]
  let qlabel (i : Fin n) := ZMod.val '' label i
  have qe (i j : Fin n) : qlabel i = qlabel j ↔ label i = label j :=
    (Set.image_injective.mpr (ZMod.val_injective (p ^ a))).eq_iff
  have q0 (i : Fin n) : qlabel i = {0} ↔ label i = {0} := by
    have eq : ZMod.val '' label i = ZMod.val '' ({0} : Set (ZMod (p ^ a))) ↔
        label i = {0} := (Set.image_injective.mpr (ZMod.val_injective (p ^ a))).eq_iff
    simpa only [qlabel, Set.image_singleton, ZMod.val_zero] using eq
  refine ⟨⟨a, le_rfl, finrank F K,
    primePower_real_relativeDegree_ge_two odd root F, qlabel, tower,
    primePower_tame_smallDual root F tame θ cells pres missing, ?_, ?_⟩⟩
  · simpa only [q0] using single
  · simpa only [q0, qe] using gram

private theorem primePower_exists_tameRealTrace (odd : 2 < p)
    (root : IsPrimitiveRoot ζ (p ^ (a + 1))) (F : IntermediateField ℚ K) [IsTotallyReal F]
    (tame : ¬p ∣ Nat.card F.fixingSubgroup) :
    ∃ (n : ℕ) (θ : Basis (Fin n) ℚ F) (cells : Fin n → Finset (ZMod (p ^ (a + 1)))),
      IsPrimePowerPeriodPresentation ζ F θ cells ∧ PrimePowerMissingFibers cells ∧
      Nonempty (PrimePowerRealTraceData p a θ) := by
  obtain ⟨n, θ, cells, pres, missing, orbits⟩ := primePower_exists_tamePresentation_with_orbits root F tame
  exact ⟨n, θ, cells, pres, missing,
    primePower_tameRealTrace_of_orbits odd root F tame θ cells pres missing orbits⟩

/-- Every totally real intermediate field has a written period basis
with the first tame level's trace blocks in those same coordinates. -/
theorem primePower_exists_realTracePresentation (odd : 2 < p)
    (root : IsPrimitiveRoot ζ (p ^ (a + 1))) (F : IntermediateField ℚ K) [IsTotallyReal F] :
    ∃ (n : ℕ) (θ : Basis (Fin n) ℚ F) (cells : Fin n → Finset (ZMod (p ^ (a + 1)))),
      IsPrimePowerPeriodPresentation ζ F θ cells ∧ PrimePowerMissingFibers cells ∧
      Nonempty (PrimePowerRealTraceData p a θ) := by
  induction a generalizing K with
  | zero =>
    let : NeZero (p ^ (0 + 1)) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
    let : IsGalois ℚ K := IsCyclotomicExtension.isGalois {p ^ (0 + 1)} ℚ K
    apply primePower_exists_tameRealTrace odd root F
    intro h
    have dim : finrank ℚ K = p - 1 := by
      rw [IsCyclotomicExtension.Rat.finrank (p ^ (0 + 1)) K, Nat.totient_prime_pow_succ hp.out]
      simp
    have div : Nat.card F.fixingSubgroup ∣ p - 1 := by
      rw [IsGalois.card_fixingSubgroup_eq_finrank, ← dim]
      exact ⟨finrank ℚ F, (finrank_mul_finrank ℚ F K).symm.trans (Nat.mul_comm _ _)⟩
    exact (not_le_of_gt (Nat.sub_lt hp.out.pos (by decide)))
      (Nat.le_of_dvd (Nat.sub_pos_of_lt hp.out.one_lt) (h.trans div))
  | succ a ih =>
    by_cases h : p ∣ Nat.card F.fixingSubgroup
    · let E := IntermediateField.adjoin ℚ ({ζ ^ p} : Set K)
      have incl : F ≤ E := primePower_le_previous_of_dvd (by omega) (Nat.succ_pos a) root F h
      let : NeZero (p ^ (a + 1)) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
      have lowerRoot : IsPrimitiveRoot (ζ ^ p) (p ^ (a + 1)) := root.pow
        (pow_pos hp.out.pos _) (by rw [pow_succ, mul_comm])
      let : IsCyclotomicExtension {p ^ (a + 1)} ℚ E :=
        lowerRoot.intermediateField_adjoin_isCyclotomicExtension ℚ
      let z : E := IntermediateField.AdjoinSimple.gen ℚ (ζ ^ p)
      have hz : IsPrimitiveRoot z (p ^ (a + 1)) :=
        IsPrimitiveRoot.of_map_of_injective (f := E.val) lowerRoot E.val.injective
      let e := (F.restrictAlgEquiv incl).symm
      let : IsTotallyReal (F.restrict incl) := IsTotallyReal.ofRingEquiv e.symm.toRingEquiv
      obtain ⟨n, θ, cells, pres, missing, ⟨D⟩⟩ := ih hz (F.restrict incl)
      refine ⟨n, θ.map e.toLinearEquiv, _, primePower_liftPresentation F E incl z rfl θ cells pres,
        primePower_liftMissing missing, ⟨⟨D.precedingExponent, D.exponent_le.trans (Nat.le_succ _),
        D.relativeDegree, D.relativeDegree_two_le, D.label, ?_, ?_, ?_, ?_⟩⟩⟩
      · rw [← e.toLinearEquiv.finrank_eq]
        exact D.degree_eq
      · intro i
        rw [traceDual_map, ← e.toLinearEquiv.finrank_eq]
        simpa only [map_nsmul] using (D.dual_integral i).map e
      · intro i
        change Algebra.trace ℚ F (e (θ i)) = _
        rw [Algebra.trace_eq_of_algEquiv, D.trace_eq]
      · intro i j
        change Algebra.trace ℚ F (e (θ i) * e (θ j)) = _
        rw [← map_mul, Algebra.trace_eq_of_algEquiv, D.gram_eq]
    · exact primePower_exists_tameRealTrace odd root F h

end PrimeFiltration
