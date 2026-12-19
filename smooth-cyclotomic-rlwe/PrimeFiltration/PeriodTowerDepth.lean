import PrimeFiltration.PeriodTowerStep
import QL.Data.Arith.Primes

namespace PrimeFiltration.OneField

open QL Module NumberField

/-- The remaining depth counts prime factors with multiplicity. -/
def periodTowerDepth (n : ℕ) : ℕ := n.primeFactorsList.length

theorem periodTowerDepth_poly {Γ : Ctx} {n : Γ.ι → ℕ} (hn : PolyU Γ n) (pos : ∀ i, 0 < n i) :
    PolyU Γ fun i => periodTowerDepth (n i) :=
  (hn.toPoly.primeFactorsList hn fun i _ _ dv => Nat.le_of_dvd (pos i) dv).un_length

theorem periodTowerDepth_zero {n : ℕ} (npos : 0 < n) :
    periodTowerDepth n = 0 ↔ n = 1 := by
  constructor
  · intro h
    have empty : n.primeFactorsList = [] := List.length_eq_zero_iff.1 h
    have p := Nat.prod_primeFactorsList npos.ne'
    rw [empty, List.prod_nil] at p
    exact p.symm
  · rintro rfl
    simp [periodTowerDepth]

theorem periodTowerDepth_next {n : ℕ} (n1 : 1 < n) :
    periodTowerDepth n = periodTowerDepth (periodTowerNextDegree n) + 1 := by
  obtain ⟨prime,pos,_,mul⟩ := periodTowerNextDegree_spec n1
  have e := Nat.perm_primeFactorsList_mul pos.ne' prime.ne_zero
  rw [mul, Nat.primeFactorsList_prime prime] at e
  exact e.length_eq.trans (by simp [periodTowerDepth])

theorem periodTowerDepth_pow_le {n : ℕ} (n0 : 0 < n) :
    2^(periodTowerDepth n) ≤ n := by
  change 2^n.primeFactorsList.length ≤ n
  exact (List.pow_length_le_prod n.primeFactorsList 2
    (fun _ h => (Nat.prime_of_mem_primeFactorsList h).two_le)).trans_eq (Nat.prod_primeFactorsList n0.ne')

theorem periodTowerDepth_real_le {n p : ℕ} (n0 : 0 < n) (np : n ≤ p) :
    (periodTowerDepth n : ℝ) ≤ 2*Real.log (2*(p : ℝ)) := by
  have h := Real.log_le_log (show (0 : ℝ) < (2 : ℝ)^(periodTowerDepth n) by positivity)
    (show (2 : ℝ)^(periodTowerDepth n) ≤ 2*(p : ℝ) by
      exact_mod_cast (periodTowerDepth_pow_le n0).trans (np.trans (by omega)))
  rw [Real.log_pow] at h
  have two : (1/2 : ℝ) ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (2:ℝ)⁻¹)
    rw [Real.log_inv] at h
    linarith
  have d := mul_le_mul_of_nonneg_left two (Nat.cast_nonneg (periodTowerDepth n))
  linarith

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K}

/-- The root of the computed tower can use its canonical period cells in
the originally supplied intermediate field. -/
theorem periodTowerRootPresentation (hz : IsPrimitiveRoot ζ p) (hp : 2 < p)
    (F : IntermediateField ℚ K) [IsTotallyReal F] :
    ∃ (θ : Basis (Fin (finrank ℚ F)) ℚ F) (A : Fin (finrank ℚ F) → Finset (ZMod p)),
      IsPeriodPresentation ζ F θ A ∧ (∀ i, (A i).card = finrank F K) ∧
      writeCells A = periodTowerCells p (finrank ℚ F) := by
  have even := even_iff_two_dvd.1 (Nat.Prime.even_sub_one Fact.out hp.ne')
  have dv := (periodRealDegree_dvd hp F).trans (show (p-1)/2 ∣ p-1 from
    ⟨2,(Nat.div_mul_cancel even).symm⟩)
  let L := periodTowerField p K (finrank ℚ F)
  have le : L ≤ F := periodTowerField_le_of_dvd F dvd_rfl
  have rank : finrank ℚ L = finrank ℚ F := periodTowerField_degree dv
  have eq : L = F := IntermediateField.eq_of_le_of_finrank_eq le rank
  let : IsTotallyReal L := eq.symm ▸ (inferInstance : IsTotallyReal F)
  obtain ⟨θ,pres,size,cells⟩ := periodTowerCells_spec hz dv
  let A := periodTowerCellFamily dv
  have transfer {D E : IntermediateField ℚ K} (e : D = E) {s : ℕ}
      (θ' : Basis (Fin s) ℚ D) (B : Fin s → Finset (ZMod p))
      (pr : IsPeriodPresentation ζ D θ' B) (sz : ∀ i, (B i).card = finrank D K) :
      ∃ θ'' : Basis (Fin s) ℚ E, IsPeriodPresentation ζ E θ'' B ∧
        (∀ i, (B i).card = finrank E K) := by
    subst E
    exact ⟨θ', pr, sz⟩
  obtain ⟨θ',pres',size'⟩ := transfer eq θ A pres size
  exact ⟨θ',A,pres',size',cells⟩

end PrimeFiltration.OneField
