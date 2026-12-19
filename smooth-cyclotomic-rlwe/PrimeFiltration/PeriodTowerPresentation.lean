import PrimeFiltration.PeriodTowerRepresentatives
import PrimeFiltration.PeriodTowerPeriodTrace

namespace PrimeFiltration.OneField

open Module NumberField Finset

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {d : ℕ}

private theorem periodTowerCellFamily_card (dvd : d ∣ p-1) (i : Fin d) :
    (periodTowerCellFamily dvd i).card = finrank (periodTowerField p K d) K := by
  classical
  let H := periodPowerSubgroup p d
  let e := periodExponentEquiv p K
  let r := periodTowerOrderedUnit dvd i
  let : Fintype H := Fintype.ofFinite H
  have eq : periodTowerCellFamily dvd i = Finset.univ.image (fun u : H => ((r * u.1 : (ZMod p)ˣ) : ZMod p)) := by
    ext a
    simpa only [Finset.mem_image, Finset.mem_univ, true_and, eq_comm (a := a)] using
      periodTowerCellFamily_coset dvd i a
  rw [eq, Finset.card_image_of_injective, Finset.card_univ]
  · rw [show finrank (periodTowerField p K d) K = Nat.card (H.comap e.toMonoidHom) from
      IntermediateField.finrank_fixedField_eq_card _, Subgroup.comap_equiv_eq_map_symm',
      ← Nat.card_eq_fintype_card (α := H)]
    exact Nat.card_congr (e.symm.subgroupMap H).toEquiv
  · intro u v h
    exact Subtype.ext (mul_left_cancel (Units.ext h))

private theorem periodTowerCellFamily_neg (hz : IsPrimitiveRoot ζ p)
    (dvd : d ∣ p-1) [IsTotallyReal (periodTowerField p K d)] (i : Fin d) :
    ((periodTowerCellFamily dvd i).image (fun a => -a)) = periodTowerCellFamily dvd i := by
  classical
  let H := periodPowerSubgroup p d
  let n : H := ⟨-1, periodPowerSubgroup_neg_of_real hz d⟩
  ext a
  simp only [Finset.mem_image, periodTowerCellFamily_coset]
  constructor
  · rintro ⟨_,⟨u,rfl⟩,rfl⟩
    exact ⟨u*n, by simp [n]⟩
  · rintro ⟨u,rfl⟩
    refine ⟨-((periodTowerOrderedUnit dvd i * u.1 : (ZMod p)ˣ) : ZMod p), ?_, neg_neg _⟩
    exact ⟨u*n, by simp [n]⟩

/-- The actual sorted output encodes a Gaussian period basis of the field
selected by its degree. -/
theorem periodTowerCells_spec (hz : IsPrimitiveRoot ζ p) (dvd : d ∣ p-1)
    [IsTotallyReal (periodTowerField p K d)] :
    let F := periodTowerField p K d
    ∃ θ : Basis (Fin d) ℚ F,
      IsPeriodPresentation ζ F θ (periodTowerCellFamily dvd) ∧
      (∀ i, (periodTowerCellFamily dvd i).card = finrank F K) ∧
      writeCells (periodTowerCellFamily dvd) = periodTowerCells p d := by
  classical
  intro F
  let C := periodTowerCellFamily dvd
  let r := periodTowerOrderedUnit dvd
  let θ' (i : Fin d) := Algebra.trace F K (ζ ^ (r i : ZMod p).val)
  have vals (i : Fin d) : (θ' i : K) = period ζ (C i) :=
    periodTowerPeriod_trace hz d (r i) (C i) (periodTowerCellFamily_coset dvd i)
  have generators : ⊤ ≤ Submodule.span ℚ (Set.range θ') := by
    intro x _
    obtain ⟨y,rfl⟩ := Algebra.trace_surjective F K x
    let tr := (Algebra.trace F K).restrictScalars ℚ
    let B := shiftedRationalBasis hz
    change tr y ∈ _
    rw [show tr y = ∑ i, B.repr y i • tr (B i) by
      simp_rw [← tr.map_smul, ← map_sum, Basis.sum_repr]]
    apply Submodule.sum_mem
    intro i _
    apply Submodule.smul_mem
    apply Submodule.subset_span
    have lt : i.val+1 < p := by have := i.isLt; omega
    let u := Units.mk0 ((i.val+1 : ℕ) : ZMod p) (by
      intro eq
      have h := congrArg ZMod.val eq
      rw [ZMod.val_natCast_of_lt lt, ZMod.val_zero] at h
      omega)
    have row : B i = ζ ^ (u : ZMod p).val := by
      rw [shiftedRationalBasis_apply, show (u : ZMod p).val = i.val+1 from ZMod.val_natCast_of_lt lt]
    obtain ⟨j,jmem,_⟩ := periodTowerCellFamily_partition dvd (u : ZMod p) u.ne_zero
    obtain ⟨w,hw⟩ := (periodTowerCellFamily_coset dvd j u).1 jmem
    have uu : u = r j * w.1 := Units.ext hw
    have same (a : ZMod p) : a ∈ C j ↔ ∃ v : periodPowerSubgroup p d, a = ↑(u*v.1) := by
      rw [periodTowerCellFamily_coset, uu]
      exact ⟨fun ⟨v,e⟩ => ⟨w⁻¹*v, by simpa [mul_assoc] using e⟩,
        fun ⟨v,e⟩ => ⟨w*v, by simpa [mul_assoc] using e⟩⟩
    refine ⟨j, Subtype.ext ?_⟩
    rw [vals]
    exact (row ▸ periodTowerPeriod_trace hz d u (C j) same).symm
  have card : Fintype.card (Fin d) = finrank ℚ F := by
    rw [Fintype.card_fin, periodTowerField_degree dvd]
  let θ := basisOfTopLeSpanOfCardEqFinrank θ' generators card
  refine ⟨θ, ⟨⟨periodPowerSubgroup p d,fun i => ⟨r i,?_⟩⟩,
      periodTowerCellFamily_partition dvd, periodTowerCellFamily_neg hz dvd,
      fun i => ?_⟩, periodTowerCellFamily_card dvd, periodTowerCellFamily_write dvd⟩
  · intro a
    simpa only [Units.val_mul] using periodTowerCellFamily_coset dvd i a
  · simpa only [θ, coe_basisOfTopLeSpanOfCardEqFinrank] using vals i

end PrimeFiltration.OneField
