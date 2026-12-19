import PrimeFiltration.DeterminantWrittenLattice
import PrimeFiltration.PeriodFieldArithmetic

namespace PrimeFiltration.RankOne
open QL QL.P01 OneField NumberField Matrix Module
open scoped Pointwise

/-- Laplace expansion over arbitrary written period coordinates. For each
fixed rank, the expansion has polynomial bit cost. -/
def periodDetCoeff {n : ℕ} (T : Fin n → Fin n → Fin n → ℚ) :
    (r : ℕ) → Matrix (Fin r) (Fin r) (Fin n → ℚ) → Fin n → ℚ
  | 0, _ => fun _ => -1
  | r+1, G => ∑ j : Fin (r+1), ((-1 : ℚ)^j.val) •
      periodProduct T (G 0 j) (periodDetCoeff T r (G.submatrix Fin.succ j.succAbove))

private abbrev RowIndices (n : ℕ) := ((Fin n × Fin n) × Fin n) × Fin n

private def determinantProducts {n : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (C : Fin 4 → Matrix (Fin n) (Fin n) ℚ) (j : RowIndices n) : Fin n → ℚ :=
  periodProduct T
    (periodProduct T (periodProduct T (C 0 j.1.1.1) (C 1 j.1.1.2)) (C 2 j.1.2)) (C 3 j.2)

/-- Extract the determinant ideal and determinant metric directly from
the rank-four target input in arbitrary absolute period degree. -/
noncomputable def periodWrittenDeterminant {n : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (x : WrittenLattice n 4) : WrittenLattice n 1 :=
  let C (i : Fin 4) : Matrix (Fin n) (Fin n) ℚ := of fun j a => (x.1 i).2 j a / (x.1 i).1
  let rows : Matrix (Fin n) (Fin n) ℚ :=
    of (rankBasis n (Submodule.span ℤ (Set.range (determinantProducts T C))))
  (fun _ => (rows.den, rows.num), fun _ _ => periodDetCoeff T 4 x.2)

theorem periodDetCoeff_poly {Γ : Ctx} {n : Γ.ι → ℕ} {r : ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {G : ∀ i, Matrix (Fin r) (Fin r) (Fin (n i) → ℚ)}
    (hn : PolyEnum Γ fun i => Fin (n i)) (hT : Poly Γ T) (hG : Poly Γ G) :
    Poly Γ fun i => periodDetCoeff (T i) r (G i) := by
  induction r generalizing Γ with
  | zero => exact Poly.lam hn (Poly.const (-1 : ℚ))
  | succ r ih =>
    let J := Fin (r+1)
    let Δ := Γ.all fun _ => J
    have j : Poly Δ fun u => u.2.1 := Poly.var
    have minor : Poly Δ fun u => (G u.1).submatrix Fin.succ u.2.1.succAbove := by
      apply Poly.lam (PolyEnum.const (ι := Fin r))
      apply Poly.lam (PolyEnum.const (ι := Fin r))
      simp only [Matrix.submatrix_apply, Fin.succAbove]
      poly; exact hG.weaken
    have coeff : Poly Δ fun u => (-1 : ℚ)^u.2.1.val := by
      exact (Poly.const (-1 : ℚ)).rat_pow
        (Poly.un_fin_val j (PBd.const (r+1)))
    have next := ih hn.weaken hT.weaken minor
    have chosen : Poly Δ fun u => G u.1 0 u.2.1 := (hG.weaken.app (Poly.const (0 : J))).app j
    have term := periodProduct_poly hT.weaken chosen next
    have scaled : Poly Δ fun u => ((-1 : ℚ)^u.2.1.val) •
        periodProduct (T u.1) (G u.1 0 u.2.1)
          (periodDetCoeff (T u.1) r ((G u.1).submatrix Fin.succ u.2.1.succAbove)) := by
      apply Poly.lam hn.weaken
      exact coeff.weaken.rat_mul (term.weaken.app Poly.var)
    have terms : Poly Γ fun i (j : J) => ((-1 : ℚ)^j.val) •
        periodProduct (T i) (G i 0 j) (periodDetCoeff (T i) r ((G i).submatrix Fin.succ j.succAbove)) :=
      Poly.lam PolyEnum.const scaled
    apply Poly.lam hn
    simp only [periodDetCoeff, Finset.sum_apply]
    apply Poly.finset_sum (Poly.const (1 : ℚ)) (Poly.finset_univ PolyEnum.const)
    poly

set_option maxHeartbeats 500000 in
theorem periodWrittenDeterminant_poly {Γ : Ctx} {n : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ} {x : ∀ i, WrittenLattice (n i) 4}
    (hn : PolyU Γ n) (hT : Poly Γ T) (hx : Poly Γ x) :
    Poly Γ fun i => periodWrittenDeterminant (T i) (x i) := by
  let C (i : Γ.ι) (j : Fin 4) : Matrix (Fin (n i)) (Fin (n i)) ℚ :=
    Matrix.of fun (k l : Fin (n i)) => ((x i).1 j).2 k l / ((x i).1 j).1
  have nEnum := PolyEnum.fin hn
  have hC : Poly Γ C := by
    apply Poly.lam PolyEnum.const
    apply Poly.lam nEnum.weaken
    apply Poly.lam nEnum.weaken.weaken
    simp only [C, Matrix.of_apply]
    poly
  have hProd : Poly Γ fun i => determinantProducts (T i) (C i) := by
    apply Poly.lam (((nEnum.prod nEnum).prod nEnum).prod nEnum)
    simp only [determinantProducts]
    apply periodProduct_poly hT.weaken
    · apply periodProduct_poly hT.weaken
      · apply periodProduct_poly hT.weaken <;> poly
      · poly
    · poly
  have rows := (Poly.zspan_range (Poly.lam nEnum (Poly.const (0 : ℚ))) hProd).rankBasis nEnum
  have gram := periodDetCoeff_poly nEnum hT hx.snd
  change Poly Γ fun i => _
  exact (Poly.lam PolyEnum.const (rows.matrix_den.weaken.mk rows.matrix_num.weaken)).mk
    (Poly.lam PolyEnum.const (Poly.lam PolyEnum.const gram.weaken.weaken))

variable {p n : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ F} {A : Fin n → Finset (ZMod p)}

theorem decode_periodDetCoeff (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ F θ A)
    (size : ∀ i, (A i).card = finrank F K) (r : ℕ)
    (G : Matrix (Fin r) (Fin r) (Fin n → ℚ)) :
    let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
    θ.equivFun.symm (periodDetCoeff T r G) = (G.map θ.equivFun.symm).det := by
  let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
  change θ.equivFun.symm (periodDetCoeff T r G) = _
  induction r with
  | zero =>
    rw [periodDetCoeff, Matrix.det_fin_zero]
    exact decode_periodOne hz pres
  | succ r ih =>
    rw [periodDetCoeff, Matrix.det_succ_row_zero, map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [LinearEquiv.map_smul, decode_periodProduct hz pres size, ih]
    change ((-1 : ℚ)^j.val) • (θ.equivFun.symm (G 0 j) *
      ((G.map θ.equivFun.symm).submatrix Fin.succ j.succAbove).det) = _
    simp [Algebra.smul_def, mul_assoc]

private theorem periodSpanProduct {α β : Type} (a : α → F) (b : β → F) :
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

/-- The generalized computation returns the actual product ideal and the
actual Gram determinant from the target's written lattice encoding. -/
theorem periodWrittenDeterminant_spec (hz : IsPrimitiveRoot ζ p)
    (pres : IsPeriodPresentation ζ F θ A) (size : ∀ i, (A i).card = finrank F K)
    (v₀ : Place F) (x : WrittenLattice n 4) (U : LatData F (Fin 4))
    (hx : IsEncodingOf θ x U.lat) :
    let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
    let y := periodWrittenDeterminant T x
    Submodule.span ℤ (Set.range (idealVector θ y 0)) =
        ((∏ i, U.ideal i : FractionalIdealOf F) : Submodule (RingOfIntegers F) F).restrictScalars ℤ ∧
      θ.equivFun.symm (y.2 0 0) = U.T.det := by
  let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
  let C (i : Fin 4) : Matrix (Fin n) (Fin n) ℚ := of fun j a => (x.1 i).2 j a / (x.1 i).1
  let Z := Submodule.span ℤ (Set.range (determinantProducts T C))
  let R : Matrix (Fin n) (Fin n) ℚ := of (rankBasis n Z)
  let y := periodWrittenDeterminant T x
  let read := θ.equivFun.symm
  have orig (i : Fin 4) : Submodule.span ℤ (Set.range fun j => read (C i j)) =
      (U.ideal i : Submodule (RingOfIntegers F) F).restrictScalars ℤ := by
    ext t
    have h := hx.2.1 (Pi.single i t)
    change (Pi.single i t ∈ directSumOfIdeals U.ideal ↔ _) at h
    rw [mem_directSumOfIdeals] at h
    change t ∈ Submodule.span ℤ (Set.range (idealVector θ x i)) ↔ t ∈ U.ideal i
    constructor
    · intro ht
      have all := h.mpr (fun j => by
        obtain rfl | ne := eq_or_ne j i
        · simpa using ht
        · rw [Pi.single_eq_of_ne ne]
          exact Submodule.zero_mem _)
      simpa using all i
    · intro ht
      have all := h.mp (fun j => by
        obtain rfl | ne := eq_or_ne j i
        · simpa using ht
        · rw [Pi.single_eq_of_ne ne]
          exact Submodule.zero_mem _)
      simpa using all i
  have origMetric : x.2.map read = U.T := by
    apply Matrix.ext
    intro i j
    exact v₀.injective (congrFun₂ ((hx.2.2 v₀).symm.trans (U.over v₀)) i j)
  have decodedRows : idealVector θ y 0 = fun j => read (R j) := by
    funext j
    apply read.injective.eq_iff.2
    funext a
    exact R.num_div_den j a
  refine ⟨?_, (decode_periodDetCoeff hz pres size 4 x.2).trans (congrArg Matrix.det origMetric)⟩
  change Submodule.span ℤ (Set.range (idealVector θ y 0)) = _
  rw [decodedRows]
  let f := read.toLinearMap.restrictScalars ℤ
  have dim : QCoord.dim (Fin n → ℚ) = n := by
    change Enumeration.card (Fin n) * 1 = n
    simp
  have rows : Submodule.span ℤ (Set.range R) = Z :=
    span_rankBasis (Submodule.fg_span (Set.finite_range _)) ((finrank_le_qdim Z).trans dim.le)
  have mapped : (Submodule.span ℤ (Set.range R)).map f =
      (Submodule.span ℤ (Set.range (determinantProducts T C))).map f :=
    congrArg (Submodule.map f) rows
  simp only [Submodule.map_span] at mapped
  rw [← Set.range_comp' (fun t : Fin n → ℚ => f t) R,
    ← Set.range_comp' (fun t : Fin n → ℚ => f t) (determinantProducts T C)] at mapped
  refine mapped.trans ?_
  change Submodule.span ℤ (Set.range fun j => read (determinantProducts T C j)) = _
  have products (l : RowIndices n) : read (determinantProducts T C l) =
      read (C 0 l.1.1.1) * read (C 1 l.1.1.2) * read (C 2 l.1.2) * read (C 3 l.2) := by
    unfold determinantProducts
    rw [decode_periodProduct hz pres size, decode_periodProduct hz pres size, decode_periodProduct hz pres size]
  simp only [products]
  let a (i : Fin 4) (j : Fin n) := read (C i j)
  change Submodule.span ℤ (Set.range fun j : RowIndices n => a 0 j.1.1.1 * a 1 j.1.1.2 * a 2 j.1.2 * a 3 j.2) = _
  rw [periodSpanProduct (fun j : (Fin n × Fin n) × Fin n => a 0 j.1.1 * a 1 j.1.2 * a 2 j.2) (a 3),
    periodSpanProduct (fun j : Fin n × Fin n => a 0 j.1 * a 1 j.2) (a 2),
    periodSpanProduct (a 0) (a 1)]
  simp only [a, orig]
  simp only [Fin.prod_univ_four, FractionalIdeal.coe_mul, Submodule.restrictScalars_mul]

/-- The metric entry computed from the arbitrary-degree encoding is the
base of the actual upstream rectangular Weyl metric powers. -/
theorem periodWrittenDeterminant_weyl (hz : IsPrimitiveRoot ζ p)
    (pres : IsPeriodPresentation ζ F θ A) (size : ∀ i, (A i).card = finrank F K)
    (v₀ : Place F) (x : WrittenLattice n 4) (U : LatData F (Fin 4))
    (hx : IsEncodingOf θ x U.lat) (k : ℕ) :
    let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
    let H := θ.equivFun.symm ((periodWrittenDeterminant T x).2 0 0)
    ∃ pos : ∀ v : Place F, 0 < v H,
      ((U.weyl (k • Shape.ω 4 4)).lat.reindex (determinantCoordinate k)) =
        powerLine (∏ i, U.ideal i) H pos k := by
  let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
  let H := θ.equivFun.symm ((periodWrittenDeterminant T x).2 0 0)
  have h : H = U.T.det := (periodWrittenDeterminant_spec hz pres size v₀ x U hx).2
  have pos (v : Place F) : 0 < v H := by
    rw [h, RingHom.map_det]
    exact (U.pos v).det_pos
  exact ⟨pos, weyl_reindex_eq_powerLine U H h pos k⟩

end PrimeFiltration.RankOne
