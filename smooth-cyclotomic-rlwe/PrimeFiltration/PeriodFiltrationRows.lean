import PrimeFiltration.PeriodExactVerticesCost
import QL.LinAlg.Canonical.Solve

namespace PrimeFiltration.OneField

open QL QL.P01 Matrix Module NumberField

/-- The written pseudo-basis rows in the flattening used by the public result. -/
def periodParentRows {n δ : ℕ} (x : WrittenLattice n δ) :
    Fin (δ*n) → Fin δ → Fin n → ℚ := fun j =>
  let a := (finProdFinEquiv (m := δ) (n := n)).symm j
  Pi.single a.1 (fun k => ((x.1 a.1).2 a.2 k : ℚ)/(x.1 a.1).1)

/-- Write the generators of a coordinate group in the original integral basis. -/
noncomputable def writtenFiltrationRows {n δ : ℕ} (x : WrittenLattice n δ)
    (Y : Submodule ℤ (Fin δ → Fin n → ℚ)) : List (List ℤ) :=
  List.ofFn fun j : Fin (finrank ℤ Y) =>
    List.ofFn (intSolve (periodParentRows x) (rankBasis (finrank ℤ Y) Y j))

variable {n δ : ℕ} {F : Type} [Field F] [NumberField F]
    {θ : Basis (Fin n) ℚ F} {U : HermitianLattice F (Fin δ)}

private theorem writtenLatticeCarrier_eq_rows (x : WrittenLattice n δ) :
    writtenLatticeCarrier x = Submodule.span ℤ (Set.range (periodParentRows x)) := by
  unfold writtenLatticeCarrier
  apply congrArg (Submodule.span ℤ)
  ext z
  constructor
  · rintro ⟨j,rfl⟩
    exact ⟨finProdFinEquiv j, by simp [periodParentRows]⟩
  · rintro ⟨j,rfl⟩
    exact ⟨finProdFinEquiv.symm j, rfl⟩

private theorem rowVector_ofFn (x : WrittenLattice n δ) (c : Fin (δ*n) → ℤ) :
    rowVector θ x (List.ofFn c) = periodReadTableau θ (Equiv.refl _) (latticePoint (periodParentRows x) c) := by
  classical
  have read (a : Fin δ) (b : Fin n) :
      periodReadTableau θ (Equiv.refl (Fin δ)) (periodParentRows x (finProdFinEquiv (a,b))) =
        Pi.single a (idealVector θ x a b) := by
    ext j
    by_cases h : j = a
    · subst j
      simp [periodParentRows,periodReadTableau,idealVector]
    · simp [periodParentRows,periodReadTableau,h]
  change rowVector θ x (List.ofFn c) = periodReadTableau θ (Equiv.refl _) (∑ j, c j • periodParentRows x j)
  rw [map_sum, ← (finProdFinEquiv (m := δ) (n := n)).sum_comp]
  ext i
  simp only [rowVector, Fintype.sum_prod_type, map_zsmul, Finset.sum_apply, Pi.smul_apply, read]
  rw [Finset.sum_eq_single i]
  · apply Finset.sum_congr rfl
    intro j _
    have index : (finProdFinEquiv (i,j)).val = (i : ℕ)*n+j := by
      change (j : ℕ) + n * (i : ℕ) = _
      ac_rfl
    have lt : (i : ℕ)*n+j < (List.ofFn c).length := by
      rw [List.length_ofFn, ← index]
      exact (finProdFinEquiv (i,j)).isLt
    rw [Pi.single_eq_same, List.getD_eq_getElem _ _ lt, List.getElem_ofFn]
    exact congrArg (fun k : Fin (δ*n) => c k • idealVector θ x i j) (Fin.ext index.symm)
  · intro k _ hk
    exact Finset.sum_eq_zero fun j _ => by rw [Pi.single_eq_of_ne hk.symm,smul_zero]
  · simp

set_option maxHeartbeats 1500000 in
theorem writtenFiltrationRows_generate (x : WrittenLattice n δ) (hx : IsEncodingOf θ x U)
    (Y : WrittenSaturated θ U) :
    Generate θ x (writtenFiltrationRows x Y.1) Y.read := by
  classical
  let read := periodReadTableau θ (Equiv.refl (Fin δ))
  have inj : Function.Injective read := fun a b h => funext fun i =>
    θ.equivFun.symm.injective (congrFun h i)
  have carrier := writtenLatticeCarrier_map θ (Equiv.refl _) x U (fun z => hx.2.1 z)
  have sub : Y.1 ≤ writtenLatticeCarrier x := by
    apply (Submodule.map_le_map_iff_of_injective inj _ _).1
    rw [Y.map_read,carrier]
    exact Y.read.2.le
  have fg := (writtenLatticeCarrier_fg x).of_le sub
  let r := finrank ℤ Y.1
  let b := rankBasis r Y.1
  have mem (j : Fin r) : b j ∈ Submodule.span ℤ (Set.range (periodParentRows x)) := by
    rw [← writtenLatticeCarrier_eq_rows]
    exact sub (rankBasis_mem fg j)
  have eq (j : Fin r) :
      rowVector θ x (List.ofFn (intSolve (periodParentRows x) (b j))) = read (b j) := by
    rw [rowVector_ofFn, latticePoint_intSolve (mem j)]
  have list_eq : (writtenFiltrationRows x Y.1).map (rowVector θ x) = List.ofFn (fun j => read (b j)) := by
    simp only [writtenFiltrationRows, List.map_ofFn, Function.comp_def]
    exact congrArg List.ofFn (funext eq)
  unfold Generate
  rw [list_eq, ← Y.map_read, ← span_rankBasis fg le_rfl, Submodule.map_span, ← Set.range_comp]
  congr 1
  ext z
  simp only [Set.mem_range, Set.mem_ofPred_eq, List.mem_ofFn, Function.comp_apply]
  rfl

end PrimeFiltration.OneField
