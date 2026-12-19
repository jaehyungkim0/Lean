import PrimeFiltration.PeriodWrittenCarrier
import QL.Lattice.Hermitian.Module.Rank

namespace PrimeFiltration.OneField

open QL QL.P01 Matrix Module NumberField

variable {n δ : ℕ} {E : Type} [Field E] [NumberField E]

/-- The scheduler carries an integral coordinate submodule. The subtype
records that it is the exact written group of a saturated lattice term. -/
abbrev WrittenSaturated (θ : Basis (Fin n) ℚ E) (U : HermitianLattice E (Fin δ)) :=
  {Y : Submodule ℤ (Fin δ → Fin n → ℚ) //
    ∃ W : U.Saturated, Y.map (periodReadTableau θ (Equiv.refl _)) = W.1.restrictScalars ℤ}

noncomputable def WrittenSaturated.read {θ : Basis (Fin n) ℚ E} {U : HermitianLattice E (Fin δ)}
    (Y : WrittenSaturated θ U) : U.Saturated :=
  Y.2.choose

theorem WrittenSaturated.map_read {θ : Basis (Fin n) ℚ E} {U : HermitianLattice E (Fin δ)}
    (Y : WrittenSaturated θ U) :
    Y.1.map (periodReadTableau θ (Equiv.refl _)) = Y.read.1.restrictScalars ℤ :=
  Y.2.choose_spec

theorem WrittenSaturated.read_eq {θ : Basis (Fin n) ℚ E} {U : HermitianLattice E (Fin δ)}
    (Y : WrittenSaturated θ U) (W : U.Saturated)
    (h : Y.1.map (periodReadTableau θ (Equiv.refl _)) = W.1.restrictScalars ℤ) :
    Y.read = W := by
  apply Subtype.ext
  apply Submodule.ext
  intro x
  change x ∈ Y.read.1.restrictScalars ℤ ↔ x ∈ W.1.restrictScalars ℤ
  rw [← Y.map_read, h]

noncomputable def WrittenSaturated.rank {θ : Basis (Fin n) ℚ E} {U : HermitianLattice E (Fin δ)}
    (Y : WrittenSaturated θ U) : ℕ :=
  finrank ℤ Y.1 / n

theorem WrittenSaturated.rank_eq {θ : Basis (Fin n) ℚ E} {U : HermitianLattice E (Fin δ)}
    (Y : WrittenSaturated θ U) :
    Y.rank = moduleRank Y.read.1 := by
  have inj : Function.Injective (periodReadTableau θ (Equiv.refl (Fin δ))) := by
    intro a b h
    funext i
    exact θ.equivFun.symm.injective (congrFun h i)
  have rank : finrank ℤ Y.1 = moduleRank Y.read.1 * n := by
    have dim : finrank ℚ E = n := by simpa using finrank_eq_card_basis θ
    rw [(Submodule.equivMapOfInjective _ inj Y.1).finrank_eq, Y.map_read]
    exact (finrank_int_eq_moduleRank_mul (X := Y.read.1)).trans (congrArg (moduleRank Y.read.1 * ·) dim)
  have npos : 0 < n := by rw [← Fintype.card_fin n, ← finrank_eq_card_basis θ]; exact finrank_pos
  rw [WrittenSaturated.rank, rank, Nat.mul_div_cancel _ npos]

noncomputable def writtenSaturatedZero (θ : Basis (Fin n) ℚ E)
    (U : HermitianLattice E (Fin δ)) : WrittenSaturated θ U :=
  ⟨⊥, ⊥, by simp⟩

noncomputable def writtenSaturatedWhole (θ : Basis (Fin n) ℚ E)
    (x : WrittenLattice n δ) (U : HermitianLattice E (Fin δ)) (hx : IsEncodingOf θ x U) :
    WrittenSaturated θ U :=
  ⟨writtenLatticeCarrier x, ⊤, writtenLatticeCarrier_map θ (Equiv.refl _) x U (fun z => hx.2.1 z)⟩

theorem writtenSaturatedZero_read (θ : Basis (Fin n) ℚ E) (U : HermitianLattice E (Fin δ)) :
    (writtenSaturatedZero θ U).read = ⊥ :=
  (writtenSaturatedZero θ U).read_eq ⊥ (by simp [writtenSaturatedZero])

theorem writtenSaturatedWhole_read (θ : Basis (Fin n) ℚ E)
    (x : WrittenLattice n δ) (U : HermitianLattice E (Fin δ)) (hx : IsEncodingOf θ x U) :
    (writtenSaturatedWhole θ x U hx).read = ⊤ :=
  (writtenSaturatedWhole θ x U hx).read_eq ⊤
    (writtenLatticeCarrier_map θ (Equiv.refl _) x U (fun z => hx.2.1 z))

end PrimeFiltration.OneField
