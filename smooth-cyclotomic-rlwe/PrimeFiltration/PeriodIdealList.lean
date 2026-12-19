import PrimeFiltration.PeriodIdealPower

namespace PrimeFiltration.OneField
open QL Module NumberField Matrix Submodule
open scoped Pointwise

private def rawPeriodIdealList {n : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (L : List (Matrix (Fin n) (Fin n) ℚ)) : Set (Fin n → ℚ) :=
  L.foldl (fun X C => RankOne.periodProductSet T X (Set.range C))
    (Set.range (1 : Matrix (Fin n) (Fin n) ℚ))

private theorem rawPeriodIdealList_append {n : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (L : List (Matrix (Fin n) (Fin n) ℚ)) (C : Matrix (Fin n) (Fin n) ℚ) :
    rawPeriodIdealList T (L ++ [C]) = RankOne.periodProductSet T (rawPeriodIdealList T L) (Set.range C) := by
  let f (X : Set (Fin n → ℚ)) (C : Matrix (Fin n) (Fin n) ℚ) :=
    RankOne.periodProductSet T X (Set.range C)
  exact List.foldl_append (f := f)

private theorem rawPeriodIdealList_finite {n : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (L : List (Matrix (Fin n) (Fin n) ℚ)) : (rawPeriodIdealList T L).Finite := by
  induction L using List.reverseRecOn with
  | nil => exact Set.finite_range _
  | append_singleton L C ih =>
    rw [rawPeriodIdealList_append]
    exact ih.image2 _ (Set.finite_range _)

private theorem rawPeriodIdealList_height {n m : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (L : List (Matrix (Fin n) (Fin n) ℚ)) (len : ∀ C ∈ L, leafCount C ≤ m) :
    CoordHt (leafCount (1 : Matrix (Fin n) (Fin n) ℚ) + L.length * (leafCount T + m + 2*n))
      (rawPeriodIdealList T L) := by
  have table : HtOn (leafCount T) fun q => ∃ i j k, q = T i j k :=
    (coordHt_vec₂.1 (coordHt_family (V := fun _ : Unit => Fin n → Fin n → ℚ) (i := ()) T)).mono
      fun _ ⟨i,j,k,e⟩ => ⟨T i, ⟨i,rfl⟩, j, k, e⟩
  induction L using List.reverseRecOn with
  | nil =>
    simp only [List.length_nil, Nat.zero_mul, Nat.add_zero]
    apply coordHt_vec.2
    refine HtOn.mono (Ht.of_leafCount (1 : Matrix (Fin n) (Fin n) ℚ)) ?_
    rintro q ⟨x, hx, j, eq⟩
    obtain ⟨i, hi⟩ := hx
    exact ⟨i,j,eq.trans (congrFun hi.symm j)⟩
  | append_singleton L C ih =>
    have Lh := ih (fun M hM => len M (List.mem_append_left _ hM))
    have Ch := (coordHt_family (V := fun _ : Unit => Fin n → ℚ) (i := ()) C).of_le (len C (by simp))
    rw [rawPeriodIdealList_append]
    refine (RankOne.periodProductSet_height table Lh Ch).of_le ?_
    rw [List.length_append, List.length_singleton, Nat.add_mul, one_mul]
    omega

/-- Multiply arbitrary supplied fractional-ideal bases, compressing the
written generators after each multiplication. -/
noncomputable def periodIdealList {n : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (L : List (Matrix (Fin n) (Fin n) ℚ)) : Submodule ℤ (Fin n → ℚ) :=
  L.foldl (fun X C => RankOne.multiplyPeriodGenerators T C X)
    (span ℤ (Set.range (1 : Matrix (Fin n) (Fin n) ℚ)))

theorem periodIdealList_span {n : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (L : List (Matrix (Fin n) (Fin n) ℚ)) :
    periodIdealList T L = span ℤ (rawPeriodIdealList T L) := by
  induction L using List.reverseRecOn with
  | nil => rfl
  | append_singleton L C ih =>
    rw [rawPeriodIdealList_append]
    have append : periodIdealList T (L ++ [C]) = RankOne.multiplyPeriodGenerators T C (periodIdealList T L) := by
      simp [periodIdealList, List.foldl_append]
    rw [append, ih]
    exact RankOne.multiplyPeriodGenerators_span T C _ (fg_span (rawPeriodIdealList_finite T L))

theorem periodIdealList_fg {n : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (L : List (Matrix (Fin n) (Fin n) ℚ)) : (periodIdealList T L).FG := by
  rw [periodIdealList_span]
  exact fg_span (rawPeriodIdealList_finite T L)

set_option maxHeartbeats 1100000 in
theorem periodIdealList_poly {Γ : Ctx} {n : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {L : ∀ i, List (Matrix (Fin (n i)) (Fin (n i)) ℚ)}
    (hn : PolyU Γ n) (hT : Poly Γ T) (hL : Poly Γ L) :
    Poly Γ fun i => periodIdealList (T i) (L i) := by
  let V i := Fin (n i) → ℚ
  let M i := Matrix (Fin (n i)) (Fin (n i)) ℚ
  let One i := (1 : M i)
  let Inv (i : Γ.ι) (u : List (M i)) (X : Submodule ℤ (V i)) :=
    X = span ℤ (rawPeriodIdealList (T i) u)
  have en := PolyEnum.fin hn
  have zero : Poly Γ fun i => (0 : V i) := Poly.lam en (Poly.const (0 : ℚ))
  have hOne : Poly Γ One := Poly.matrix_one (Poly.const (1 : ℚ)) en
  have init := Poly.zspan_range zero hOne
  have dim : PBd Γ fun i => QCoord.dim (V i) := hn.bd.of_le fun p => by
    change Enumeration.card (Fin (n p)) * 1 ≤ n p
    simp
  have height : PBd Γ fun i => leafCount (One i) + (L i).length * (leafCount (T i) + leafCount (L i) + 2 * n i) :=
    hOne.leafCount.add (hL.un_length.bd.mul ((hT.leafCount.add hL.leafCount).add ((PBd.const 2).mul hn.bd)))
  have small : Small Γ (fun i => Submodule ℤ (V i)) fun i X => ∃ u, u <+: L i ∧ Inv i u X := by
    apply (Small.basis zero dim (dim.basisBits height)).mono
    rintro i X ⟨u, hpre, eq⟩
    change X = span ℤ (rawPeriodIdealList (T i) u) at eq
    subst X
    have fg := fg_span (R := ℤ) (rawPeriodIdealList_finite (T i) u)
    refine ⟨fg, ?_⟩
    apply CoordHt.basis _ fg rfl
    have localHeight := rawPeriodIdealList_height (m := leafCount (L i)) (T i) u
      (fun C hC => leafCount_le_of_mem (hpre.sublist.subset hC))
    exact localHeight.of_le (Nat.add_le_add_left (Nat.mul_le_mul_right _ hpre.length_le) _)
  unfold periodIdealList
  refine Poly.foldl_inv Inv hL init (fun _ => rfl) ?_ small ?_
  · intro i u C _ X _ eq
    change X = span ℤ (rawPeriodIdealList (T i) u) at eq
    subst X
    change RankOne.multiplyPeriodGenerators (T i) C _ = span ℤ (rawPeriodIdealList (T i) (u ++ [C]))
    rw [rawPeriodIdealList_append]
    exact RankOne.multiplyPeriodGenerators_span (T i) C _ (fg_span (rawPeriodIdealList_finite (T i) u))
  · exact RankOne.multiplyPeriodGenerators_poly en.weaken hT.weaken Poly.var.snd Poly.var.fst

set_option maxHeartbeats 950000 in
/-- The compressed computation decodes to the exact product of the
fractional ideals represented by the list. -/
theorem periodIdealList_eq_of_table {n : ℕ} {F : Type} [Field F] [NumberField F]
    {θ : Basis (Fin n) ℚ F} {T : Fin n → Fin n → Fin n → ℚ} (hT : IsMultiplicationTable θ T)
    {I : Type}
    (L : List I) (rows : I → Matrix (Fin n) (Fin n) ℚ) (ideals : I → FractionalIdealOf F)
    (basis : ∀ i ∈ L, span ℤ (Set.range fun j => θ.equivFun.symm (rows i j)) =
      (ideals i : Submodule (RingOfIntegers F) F).restrictScalars ℤ)
    (one : (span ℤ (Set.range (1 : Matrix (Fin n) (Fin n) ℚ))).map
      (θ.equivFun.symm.toLinearMap.restrictScalars ℤ) = (1 : Submodule (RingOfIntegers F) F).restrictScalars ℤ) :
    let read := θ.equivFun.symm.toLinearMap.restrictScalars ℤ
    (periodIdealList T (L.map rows)).map read =
      ((L.map ideals).prod : Submodule (RingOfIntegers F) F).restrictScalars ℤ := by
  let read := θ.equivFun.symm.toLinearMap.restrictScalars ℤ
  change (periodIdealList T (L.map rows)).map read = _
  rw [periodIdealList_span, Submodule.map_span]
  induction L using List.reverseRecOn with
  | nil =>
    change span ℤ (read '' Set.range (1 : Matrix (Fin n) (Fin n) ℚ)) =
      ((1 : FractionalIdealOf F) : Submodule (RingOfIntegers F) F).restrictScalars ℤ
    rw [FractionalIdeal.coe_one]
    exact (Submodule.map_span read _).symm.trans one
  | append_singleton L q ih =>
    have before := ih fun i hi => basis i (List.mem_append_left _ hi)
    have last := basis q (by simp)
    simp only [List.map_append, List.map_singleton, List.prod_append, List.prod_singleton]
    rw [rawPeriodIdealList_append, FractionalIdeal.coe_mul, Submodule.restrictScalars_mul, ← before, ← last,
      Submodule.span_mul_span]
    congr 1
    ext y
    constructor
    · rintro ⟨_, ⟨a, ha, b, ⟨j,rfl⟩, rfl⟩, rfl⟩
      rw [show read (periodProduct T a (rows q j)) = read a * read (rows q j) from
        decode_periodProduct_of_table hT a (rows q j)]
      exact Set.mul_mem_mul ⟨a,ha,rfl⟩ ⟨j,rfl⟩
    · rintro ⟨_, ⟨a,ha,rfl⟩, _, ⟨j,rfl⟩, rfl⟩
      exact ⟨periodProduct T a (rows q j),⟨a,ha,rows q j,⟨j,rfl⟩,rfl⟩,
        decode_periodProduct_of_table hT a (rows q j)⟩

variable {p n : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ F} {A : Fin n → Finset (ZMod p)}

set_option maxHeartbeats 950000 in
/-- The compressed computation decodes to the exact product of the
fractional ideals represented by the list. -/
theorem periodIdealList_eq (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ F θ A)
    (size : ∀ i, (A i).card = finrank F K) {I : Type}
    (L : List I) (rows : I → Matrix (Fin n) (Fin n) ℚ) (ideals : I → FractionalIdealOf F)
    (basis : ∀ i ∈ L, span ℤ (Set.range fun j => θ.equivFun.symm (rows i j)) =
      (ideals i : Submodule (RingOfIntegers F) F).restrictScalars ℤ)
    (one : (span ℤ (Set.range (1 : Matrix (Fin n) (Fin n) ℚ))).map
      (θ.equivFun.symm.toLinearMap.restrictScalars ℤ) = (1 : Submodule (RingOfIntegers F) F).restrictScalars ℤ) :
    let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
    let read := θ.equivFun.symm.toLinearMap.restrictScalars ℤ
    (periodIdealList T (L.map rows)).map read =
      ((L.map ideals).prod : Submodule (RingOfIntegers F) F).restrictScalars ℤ := by
  exact periodIdealList_eq_of_table (periodMultiplicationTable_eq hz pres size) L rows ideals basis one

end PrimeFiltration.OneField
