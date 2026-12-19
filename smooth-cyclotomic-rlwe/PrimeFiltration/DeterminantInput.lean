import PrimeFiltration.RankOneMajorized

namespace PrimeFiltration.RankOne
open QL OneField NumberField Matrix Module
open scoped Pointwise

/-- A pseudo-basis in its own coordinates, as in `LatData`. The first component
contains the two rational period rows for each coefficient ideal. The second
is the Gram matrix in that pseudo-basis, in rational period coordinates. -/
abbrev WrittenPseudoBasis (r : ℕ) := (Fin r → MatQ) × Matrix (Fin r) (Fin r) PairQ

/-- Written pseudo-basis data in the upstream `LatData` coordinate convention. -/
structure PresentsPseudoBasis {E : Type} [Field E] [NumberField E] {r : ℕ} {θ : Basis (Fin 2) ℚ E}
    (x : WrittenPseudoBasis r) (U : LatData E (Fin r)) : Prop where
  basis : ∀ i, Submodule.span ℤ (Set.range fun j => θ.equivFun.symm (x.1 i j)) =
    (U.ideal i : Submodule (RingOfIntegers E) E).restrictScalars ℤ
  gram : x.2.map θ.equivFun.symm = U.T

/-- Laplace expansion using the quadratic period multiplication routine. -/
def detCoeff (p : ℕ) : (r : ℕ) → Matrix (Fin r) (Fin r) PairQ → PairQ
  | 0, _ => fun _ => -1
  | r + 1, G => ∑ j : Fin (r+1), ((-1 : ℚ)^j.val) •
      mulCoeff p (G 0 j) (detCoeff p r (G.submatrix Fin.succ j.succAbove))

/-- All sixteen products of one row from each of the four coefficient ideals. -/
def productRows (p : ℕ) (C : Fin 4 → MatQ) :
    ((Fin 2 × Fin 2) × Fin 2) × Fin 2 → PairQ :=
  fun j => mulCoeff p
    (mulCoeff p (mulCoeff p (C 0 j.1.1.1) (C 1 j.1.1.2)) (C 2 j.1.2)) (C 3 j.2)

/-- Compress the sixteen generators to two rows, and compute the metric entry. -/
noncomputable def determinantInput (p : ℕ) (x : WrittenPseudoBasis 4) : MatQ × PairQ :=
  (Matrix.of (rankBasis 2 (Submodule.span ℤ (Set.range (productRows p x.1)))),
    detCoeff p 4 x.2)

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin 2) ℚ F} {A : Fin 2 → Finset (ZMod p)}

theorem decode_detCoeff (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ F θ A)
    (r : ℕ) (G : Matrix (Fin r) (Fin r) PairQ) :
    θ.equivFun.symm (detCoeff p r G) = (G.map θ.equivFun.symm).det := by
  induction r with
  | zero =>
    simpa only [detCoeff, powCoeff, pow_zero, one_mulVec, Matrix.det_fin_zero] using
      decode_pow hz pres (0 : PairQ) 0
  | succ r ih =>
    rw [detCoeff, Matrix.det_succ_row_zero, map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [LinearEquiv.map_smul, decodeProduct hz pres, ih]
    change ((-1 : ℚ)^j.val) • (θ.equivFun.symm (G 0 j) *
      ((G.map θ.equivFun.symm).submatrix Fin.succ j.succAbove).det) = _
    simp [Algebra.smul_def, mul_assoc]

private theorem span_product {α β : Type} (a : α → F) (b : β → F) :
    Submodule.span ℤ (Set.range fun j : α × β => a j.1 * b j.2) =
      Submodule.span ℤ (Set.range a) * Submodule.span ℤ (Set.range b) := by
  rw [Submodule.span_mul_span]
  congr 1
  ext x
  constructor
  · rintro ⟨⟨i,j⟩,rfl⟩
    exact Set.mul_mem_mul (Set.mem_range_self i) (Set.mem_range_self j)
  · rintro ⟨_, ⟨i,rfl⟩, _, ⟨j,rfl⟩, rfl⟩
    exact ⟨(i,j), rfl⟩

/-- The computed rows span the actual product of the four coefficient ideals. -/
theorem determinantInput_span (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ F θ A)
    (C : Fin 4 → MatQ) (G : Matrix (Fin 4) (Fin 4) PairQ) (I : Fin 4 → FractionalIdealOf F)
    (basis : ∀ i, Submodule.span ℤ (Set.range fun j => θ.equivFun.symm (C i j)) =
      (I i : Submodule (RingOfIntegers F) F).restrictScalars ℤ) :
    Submodule.span ℤ (Set.range fun j => θ.equivFun.symm ((determinantInput p (C,G)).1 j)) =
      ((∏ i, I i : FractionalIdealOf F) : Submodule (RingOfIntegers F) F).restrictScalars ℤ := by
  let X := Submodule.span ℤ (Set.range (productRows p C))
  let f := θ.equivFun.symm.toLinearMap.restrictScalars ℤ
  have rows : Submodule.span ℤ (Set.range (determinantInput p (C,G)).1) = X := by
    exact span_rankBasis (Submodule.fg_span (Set.finite_range _)) (finrank_le_qdim X)
  have mapRows := congrArg (Submodule.map f) rows
  change (Submodule.span ℤ _).map f = (Submodule.span ℤ (Set.range (productRows p C))).map f at mapRows
  simp only [Submodule.map_span] at mapRows
  rw [← Set.range_comp' (fun t : PairQ => f t) (determinantInput p (C,G)).1,
    ← Set.range_comp' (fun t : PairQ => f t) (productRows p C)] at mapRows
  refine mapRows.trans ?_
  change Submodule.span ℤ (Set.range fun j => θ.equivFun.symm (productRows p C j)) = _
  simp only [productRows, decodeProduct hz pres]
  let a (i : Fin 4) (j : Fin 2) := θ.equivFun.symm (C i j)
  change Submodule.span ℤ (Set.range fun j : ((Fin 2 × Fin 2) × Fin 2) × Fin 2 =>
    a 0 j.1.1.1 * a 1 j.1.1.2 * a 2 j.1.2 * a 3 j.2) = _
  rw [span_product (fun j : (Fin 2 × Fin 2) × Fin 2 => a 0 j.1.1 * a 1 j.1.2 * a 2 j.2) (a 3),
    span_product (fun j : Fin 2 × Fin 2 => a 0 j.1 * a 1 j.2) (a 2),
    span_product (a 0) (a 1)]
  simp only [a, basis]
  simp only [Fin.prod_univ_four, FractionalIdeal.coe_mul, Submodule.restrictScalars_mul]

theorem determinantInput_pos (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ F θ A)
    {x : WrittenPseudoBasis 4} {U : LatData F (Fin 4)} (hx : PresentsPseudoBasis (θ := θ) x U) :
    ∀ v : Place F, 0 < v (θ.equivFun.symm (determinantInput p x).2) := by
  intro v
  change 0 < v (θ.equivFun.symm (detCoeff p 4 x.2))
  rw [decode_detCoeff hz pres, hx.gram, RingHom.map_det]
  exact (U.pos v).det_pos

end PrimeFiltration.RankOne
