import PrimeFiltration.PrimePowerConductor
import PrimeFiltration.PeriodTowerDepth

namespace PrimeFiltration

open Module NumberField Algebra
open OneField

variable {p a : ℕ} [hp : Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p ^ (a + 1)} ℚ K]

def primePowerSubgroup (m d : ℕ) : Subgroup (ZMod m)ˣ :=
  (powMonoidHom d).range

private noncomputable def primePowerExponentEquiv (m : ℕ) [NeZero m]
    (K : Type) [Field K] [NumberField K] [IsCyclotomicExtension {m} ℚ K] :
    Gal(K/ℚ) ≃* (ZMod m)ˣ :=
  IsCyclotomicExtension.autEquivPow (K := ℚ) K
    (Polynomial.cyclotomic.irreducible_rat (Nat.pos_of_ne_zero (NeZero.ne m)))

/-- The field fixed by the subgroup of d-th powers of automorphisms. -/
noncomputable def primePowerTowerField (m : ℕ) [NeZero m] (K : Type)
    [Field K] [NumberField K] [IsCyclotomicExtension {m} ℚ K]
    (d : ℕ) : IntermediateField ℚ K :=
  IntermediateField.fixedField
    ((primePowerSubgroup m d).comap (primePowerExponentEquiv m K).toMonoidHom)

private theorem primePowerSubgroup_le (m : ℕ) {d e : ℕ} (div : d ∣ e) :
    primePowerSubgroup m e ≤ primePowerSubgroup m d := by
  obtain ⟨k, rfl⟩ := div
  rintro _ ⟨x, rfl⟩
  exact ⟨x^k, by simp only [powMonoidHom_apply, ← pow_mul, Nat.mul_comm k d]⟩

/-- Divisor degrees give nested fixed fields. -/
theorem primePowerTowerField_le (m : ℕ) [NeZero m] (K : Type)
    [Field K] [NumberField K] [IsCyclotomicExtension {m} ℚ K]
    {d e : ℕ} (div : d ∣ e) : primePowerTowerField m K d ≤ primePowerTowerField m K e :=
  IntermediateField.fixedField_le (Subgroup.comap_mono (primePowerSubgroup_le m div))

private theorem primePowerSubgroup_card (m : ℕ) [NeZero m] [IsCyclic (ZMod m)ˣ]
    {d : ℕ} (div : d ∣ m.totient) : Nat.card (primePowerSubgroup m d) = m.totient / d := by
  rw [primePowerSubgroup, IsCyclic.card_powMonoidHom_range, Nat.card_eq_fintype_card,
    ZMod.card_units_eq_totient, Nat.gcd_eq_right div]

/-- The index of the d-th power subgroup is d. -/
theorem primePowerTowerField_degree (m : ℕ) [NeZero m] [IsCyclic (ZMod m)ˣ]
    (K : Type) [Field K] [NumberField K] [IsCyclotomicExtension {m} ℚ K]
    {d : ℕ} (div : d ∣ m.totient) : finrank ℚ (primePowerTowerField m K d) = d := by
  let F := primePowerTowerField m K d
  let G := primePowerSubgroup m d
  let e := primePowerExponentEquiv m K
  have rel : finrank F K = m.totient / d := by
    rw [show finrank F K = Nat.card (G.comap e.toMonoidHom) from
      IntermediateField.finrank_fixedField_eq_card _,
      Subgroup.comap_equiv_eq_map_symm']
    exact (Nat.card_congr (e.symm.subgroupMap G).toEquiv).symm.trans
      (primePowerSubgroup_card m div)
  have tower := finrank_mul_finrank ℚ F K
  rw [rel, IsCyclotomicExtension.Rat.finrank m K] at tower
  conv at tower => rhs; rw [← Nat.mul_div_cancel' div]
  exact Nat.eq_of_mul_eq_mul_right (rel ▸ finrank_pos) tower

/-- Every intermediate field agrees with the canonical one of its degree. -/
theorem primePowerTowerField_eq (m : ℕ) [NeZero m] [IsCyclic (ZMod m)ˣ]
    (K : Type) [Field K] [NumberField K] [IsCyclotomicExtension {m} ℚ K]
    (L : IntermediateField ℚ K) : primePowerTowerField m K (finrank ℚ L) = L := by
  let : IsGalois ℚ K := IsCyclotomicExtension.isGalois {m} ℚ K
  let e := primePowerExponentEquiv m K
  let H := L.fixingSubgroup.map e.toMonoidHom
  have total : finrank ℚ K = m.totient := IsCyclotomicExtension.Rat.finrank m K
  have div : finrank ℚ L ∣ m.totient := ⟨finrank L K,
    total.symm.trans (finrank_mul_finrank ℚ L K).symm⟩
  have hc : Nat.card H = finrank L K := by
    calc
      Nat.card H = Nat.card L.fixingSubgroup :=
        (Nat.card_congr (e.subgroupMap L.fixingSubgroup).toEquiv).symm
      _ = finrank L K := IsGalois.card_fixingSubgroup_eq_finrank L
  have eq : H = primePowerSubgroup m (finrank ℚ L) := by
    apply IsCyclic.subgroup_eq_iff_card_eq.mpr
    rw [hc, primePowerSubgroup_card m div, ← total, ← finrank_mul_finrank ℚ L K,
      Nat.mul_div_cancel_left _ finrank_pos]
  rw [primePowerTowerField, ← eq]
  change IntermediateField.fixedField ((L.fixingSubgroup.map e.toMonoidHom).comap e.toMonoidHom) = L
  have comap : (L.fixingSubgroup.map e.toMonoidHom).comap e.toMonoidHom =
      L.fixingSubgroup := Subgroup.comap_map_eq_self_of_injective e.injective _
  rw [comap, IsGalois.fixedField_fixingSubgroup]

/-- Any canonical field whose degree divides half the totient is totally real. -/
theorem primePowerTowerField_totalReal (m : ℕ) [NeZero m] [IsCyclic (ZMod m)ˣ]
    (large : 2 < m) (K : Type) [Field K] [NumberField K]
    [IsCyclotomicExtension {m} ℚ K] {d : ℕ} (dvd : d ∣ m.totient / 2) :
    IsTotallyReal (primePowerTowerField m K d) := by
  let : IsCMField K := IsCyclotomicExtension.Rat.isCMField K (S := {m}) ⟨m, by simp, large⟩
  let R := maximalRealSubfield K
  let F : IntermediateField ℚ K := R.toIntermediateField (fun r => by
    rw [eq_ratCast]
    exact SubfieldClass.ratCast_mem R r)
  have tower := finrank_mul_finrank ℚ F K
  have two : finrank F K = 2 := IsQuadraticExtension.finrank_eq_two R K
  rw [two, IsCyclotomicExtension.Rat.finrank m K] at tower
  have dim : finrank ℚ F = m.totient / 2 := by omega
  have incl : primePowerTowerField m K d ≤ F :=
    (primePowerTowerField_eq m K F) ▸ (primePowerTowerField_le m K (dim.symm ▸ dvd))
  let : Algebra (primePowerTowerField m K d) R := (IntermediateField.inclusion incl).toRingHom.toAlgebra
  exact IsTotallyReal.of_algebra (primePowerTowerField m K d) R

/-- The totally real intermediate degrees divide half the totient. -/
theorem primePowerRealDegree_dvd (odd : 2 < p) (L : IntermediateField ℚ K) [IsTotallyReal L] :
    finrank ℚ L ∣ (p ^ (a + 1)).totient / 2 := by
  let m := p ^ (a + 1)
  let : NeZero m := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  have large : 2 < m := odd.trans_le (Nat.le_self_pow (Nat.succ_ne_zero a) p)
  let : IsCMField K := IsCyclotomicExtension.Rat.isCMField K (S := {m}) ⟨m, by simp, large⟩
  let R := maximalRealSubfield K
  let i : L →+* R := Subfield.inclusion (IsTotallyReal.le_maximalRealSubfield L.toSubfield)
  let : Algebra L R := i.toAlgebra
  let : IsScalarTower ℚ L R := IsScalarTower.of_algHom i.toRatAlgHom
  have e := finrank_mul_finrank ℚ R K
  rw [IsQuadraticExtension.finrank_eq_two R K, IsCyclotomicExtension.Rat.finrank m K] at e
  have dim : finrank ℚ R = m.totient / 2 := by omega
  exact ⟨finrank L R, dim.symm.trans (finrank_mul_finrank ℚ L R).symm⟩

/-- The canonical child has the computed quotient degree and is nested
in the upper field. These facts give the type and degree of a recursive call. -/
theorem primePowerTowerChild_spec (odd : 2 < p) (L : IntermediateField ℚ K) [IsTotallyReal L]
    {n : ℕ} (dim : finrank ℚ L = n) (proper : 1 < n) :
    letI : NeZero (p ^ (a + 1)) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
    let d := periodTowerNextDegree n
    let F := primePowerTowerField (p ^ (a + 1)) K d
    ∃ incl : F ≤ L, finrank ℚ F = d ∧ IsTotallyReal F ∧
      (letI : Algebra F L := (IntermediateField.inclusion incl).toRingHom.toAlgebra
       finrank F L = n.minFac) ∧ n.minFac ≤ p := by
  intro d F
  let : IsCyclic (ZMod (p ^ (a + 1)))ˣ :=
    ZMod.isCyclic_units_of_prime_pow p hp.out (by omega) _
  obtain ⟨prime, pos, _, mul⟩ := periodTowerNextDegree_spec proper
  have dn : d ∣ n := ⟨n.minFac, mul.symm⟩
  have nD : n ∣ (p ^ (a + 1)).totient := by
    have half := primePowerRealDegree_dvd (a := a) odd L
    have even : 2 ∣ (p ^ (a + 1)).totient := even_iff_two_dvd.mp (Nat.totient_even
      (odd.trans_le (Nat.le_self_pow (Nat.succ_ne_zero a) p)))
    exact (dim ▸ half).trans ⟨2, (Nat.div_mul_cancel even).symm⟩
  have incl : F ≤ L :=
    (primePowerTowerField_eq (p ^ (a + 1)) K L) ▸
      (primePowerTowerField_le (p ^ (a + 1)) K (dim.symm ▸ dn))
  have dF : finrank ℚ F = d := primePowerTowerField_degree (p ^ (a + 1)) K (dn.trans nD)
  let : Algebra F L := (IntermediateField.inclusion incl).toRingHom.toAlgebra
  let : IsScalarTower ℚ F L := IsScalarTower.of_algHom (IntermediateField.inclusion incl)
  let : FiniteDimensional F L := FiniteDimensional.right ℚ F L
  have rel := finrank_mul_finrank ℚ F L
  rw [dF, dim, ← mul] at rel
  have small := (Nat.minFac_dvd n).trans nD
  rw [Nat.totient_prime_pow_succ hp.out] at small
  refine ⟨incl, dF, IsTotallyReal.of_algebra F L, Nat.eq_of_mul_eq_mul_left pos rel, ?_⟩
  rcases prime.dvd_mul.mp small with h | h
  · exact (Nat.prime_dvd_prime_iff_eq prime hp.out).mp (prime.dvd_of_dvd_pow h) |>.le
  · exact (Nat.le_of_dvd (Nat.sub_pos_of_lt hp.out.one_lt) h).trans (Nat.sub_le _ _)

end PrimeFiltration
