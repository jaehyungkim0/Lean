import PrimeFiltration.RoundedTrial

/-! Produce diagonal factors from a full quadratic-period matrix. A zero
residual is checked in exact rational arithmetic before admitting its factors. -/

namespace PrimeFiltration.OneField

open QL QL.Descent Matrix Module Finset
open scoped MatrixOrder

abbrev Coeff := Fin 2 → ℚ
abbrev WrittenForm (r : ℕ) := Matrix (Fin r) (Fin r) Coeff
abbrev PivotData (r : ℕ) := List (Coeff × (Fin r → Coeff))

def mulCoeff (p : ℕ) (a b : Coeff) : Coeff := periodMulMatrix p a *ᵥ b

/-- The conjugate exchanges the two periods. The denominator is the norm. -/
def inverseCoeff (p : ℕ) (a : Coeff) : Coeff :=
  ![a 1 / (periodMulMatrix p a).det, a 0 / (periodMulMatrix p a).det]

def outerTerm {r : ℕ} (p : ℕ) (a : Coeff) (u : Fin r → Coeff) : WrittenForm r :=
  fun i j => mulCoeff p a (mulCoeff p (u i) (u j))

def positiveWeight (p : ℕ) (a : Coeff) : Bool :=
  decide (0 < (periodMulMatrix p a).trace ∧ 0 < (periodMulMatrix p a).det)

/-- Symmetric elimination in a fixed order, skipping zero pivots. The final
zero test detects missed off-diagonal entries on indefinite inputs. -/
def eliminate {r : ℕ} (p : ℕ) (B : WrittenForm r) : List (Fin r) → Option (PivotData r)
  | [] => if B = 0 then some [] else none
  | i :: tail =>
    if B i i = 0 then eliminate p B tail else
      let a := inverseCoeff p (B i i)
      if positiveWeight p a then
        let u := B i
        (eliminate p (B - outerTerm p a u) tail).map ((a,u) :: ·)
      else none

def diagonalFactors {r : ℕ} (p : ℕ) (B : WrittenForm r) : Option (PivotData r) :=
  eliminate p B (List.finRange r)

def reconstruct {r : ℕ} (p : ℕ) (data : PivotData r) : WrittenForm r :=
  (data.map fun t => outerTerm p t.1 t.2).sum

theorem eliminate_sound {r : ℕ} (p : ℕ) (B : WrittenForm r) (is : List (Fin r)) (ds : PivotData r)
    (ok : eliminate p B is = some ds) :
    reconstruct p ds = B ∧ ∀ t ∈ ds, 0 < (periodMulMatrix p t.1).trace ∧ 0 < (periodMulMatrix p t.1).det := by
  induction is generalizing B ds with
  | nil =>
    simp only [eliminate] at ok
    split at ok
    · cases ok
      simp [reconstruct, *]
    · contradiction
  | cons i is ih =>
    simp only [eliminate] at ok
    split at ok
    · exact ih _ _ ok
    · split at ok
      · rename_i hpos
        obtain ⟨xs, recOk, rfl⟩ := Option.map_eq_some_iff.mp ok
        obtain ⟨eq, good⟩ := ih _ _ recOk
        constructor
        · simp only [reconstruct, List.map_cons, List.sum_cons] at eq ⊢
          rw [eq]
          abel
        · intro t ht
          rcases List.mem_cons.mp ht with h | h
          · subst t
            exact of_decide_eq_true hpos
          · exact good _ h
      · contradiction

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin 2) ℚ F} {A : Fin 2 → Finset (ZMod p)}

theorem decodeProduct (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ F θ A)
    (a b : Coeff) : θ.equivFun.symm (mulCoeff p a b) = θ.equivFun.symm a * θ.equivFun.symm b := by
  rw [mulCoeff, periodMulMatrix_correct hz pres, readMul]

theorem reconstruct_atPlace {r : ℕ} (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ F θ A)
    (v : Place F) (ds : PivotData r) : evaluate θ v (reconstruct p ds) = pivotSum θ v ds := by
  induction ds with
  | nil => ext i j; simp [evaluate, reconstruct, pivotSum, Matrix.map_apply]
  | cons t ts ih =>
    ext i j
    change v (θ.equivFun.symm ((outerTerm p t.1 t.2) i j + reconstruct p ts i j)) =
      v (θ.equivFun.symm t.1) * (readFun θ v t.2 i * readFun θ v t.2 j) + pivotSum θ v ts i j
    rw [map_add, map_add]
    have tail := congrFun (congrFun ih i) j
    change v (θ.equivFun.symm (reconstruct p ts i j)) = _ at tail
    rw [tail]
    simp [outerTerm, decodeProduct hz pres, readFun]

/-- For matrix input the actual deterministic preprocessing returns factors
whose exact covariance equals the original matrix at every place. -/
theorem diagonalFactors_covariance {r : ℕ} (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ F θ A)
    (B : WrittenForm r) (ds : PivotData r) (ok : diagonalFactors p B = some ds) (v : Place F) :
    (∑ l : Fin (periodFactors p ds).length, sqf (readFun θ v ((periodFactors p ds).get l))) = evaluate θ v B := by
  obtain ⟨eq, positive⟩ := eliminate_sound p B _ ds ok
  rw [periodFactors_covariance hz pres v ds positive, ← eq, reconstruct_atPlace hz pres]

end PrimeFiltration.OneField
