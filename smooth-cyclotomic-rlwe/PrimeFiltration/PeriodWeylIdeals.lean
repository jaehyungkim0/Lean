import PrimeFiltration.PeriodIdealList
import PrimeFiltration.PeriodCalculusMapsCost
import PrimeFiltration.PeriodCalculusMetric

namespace PrimeFiltration.OneField
open QL QL.P01 QL.Shape Matrix Module NumberField Submodule
open scoped Pointwise

private def weightIndices {d : ℕ} (w : Fin d → ℕ) : List (Fin d) :=
  (List.finRange d).flatMap (fun i => List.replicate (w i) i)

private def sourceIdealRows {n d : ℕ} (x : WrittenLattice n d) (i : Fin d) :
    Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun j a => (x.1 i).2 j a / (x.1 i).1

/-- The common denominator and compressed basis of an ideal of a tableau
weight, computed from the written original pseudo-basis. -/
noncomputable def writtenWeightIdeal {n d : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (x : WrittenLattice n d) (w : Fin d → ℕ) :
    ℕ × Matrix (Fin n) (Fin n) ℤ :=
  let Z := periodIdealList T ((weightIndices w).map (sourceIdealRows x))
  let R : Matrix (Fin n) (Fin n) ℚ := Matrix.of (rankBasis n Z)
  (R.den,R.num)

set_option maxHeartbeats 950000 in
theorem writtenWeightIdeal_poly {Γ : Ctx} {n d : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {x : ∀ i, WrittenLattice (n i) (d i)} {w : ∀ i, Fin (d i) → ℕ} {m : Γ.ι → ℕ}
    (hn : PolyU Γ n) (hd : PolyU Γ d) (hT : Poly Γ T) (hx : Poly Γ x) (hw : Poly Γ w)
    (hm : PBd Γ m) (bounds : ∀ i j, w i j ≤ m i) :
    Poly Γ fun i => writtenWeightIdeal (T i) (x i) (w i) := by
  let Δ := Γ.ext (fun i => Fin (d i)) fun i j => j ∈ List.finRange (d i)
  have idx : Poly Δ fun p => p.2.1 := Poly.var
  have copies : PolyU Δ fun p => w p.1 p.2.1 :=
    PolyU.of_bd (hw.weaken.app idx) (hm.weaken.of_le fun p => bounds p.1 p.2.1)
  have indices : Poly Γ fun i => weightIndices (w i) :=
    hd.list_finRange.list_flatMap (f := fun i j => List.replicate (w i j) j) (copies.list_replicate idx)
  have original : Poly (Γ.all fun i => Fin (d i)) fun p => sourceIdealRows (x p.1) p.2.1 := by
    let Ω := Γ.all fun i => Fin (d i)
    let en := PolyEnum.fin (Γ := Ω) hn.weaken
    have src : Poly Ω fun p => (x p.1).1 p.2.1 := hx.fst.weaken.app Poly.var
    apply Poly.lam en
    apply Poly.lam en.weaken
    let Θ := (Ω.all fun i => Fin (n i.1)).all fun q => Fin (n q.1.1)
    have j : Poly Θ fun q => q.1.2.1 := Poly.var.weaken
    have a : Poly Θ fun q => q.2.1 := Poly.var
    exact (((src.snd.weaken.weaken.app j).app a).rat_intCast).rat_div src.fst.weaken.weaken.rat_natCast
  have allRows := indices.list_map (f := fun i j => sourceIdealRows (x i) j)
    (original.extMono fun _ _ _ => trivial)
  have rows := (periodIdealList_poly hn hT allRows).rankBasis (PolyEnum.fin hn)
  exact rows.matrix_den.mk rows.matrix_num

theorem writtenWeylIdeals_poly {Γ : Ctx} {n d : Γ.ι → ℕ} {ν : ∀ i, Shape (d i)}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {x : ∀ i, WrittenLattice (n i) (d i)} (hn : PolyU Γ n) (hd : PolyU Γ d)
    (flags : Flags Γ ν) (hT : Poly Γ T) (hx : Poly Γ x) :
    Poly Γ fun i (a : Fin (Enumeration.card (SST (ν i)))) =>
      writtenWeightIdeal (T i) (x i) ((Enumeration.equiv (SST (ν i)) a).1.wt) := by
  have ind := periodEnumerationIndex_poly flags.enum
  have weights := Poly.word_wt hd.weaken ind.val
  apply Poly.lam (PolyEnum.fin flags.enum.enumCard)
  exact writtenWeightIdeal_poly hn.weaken hd.weaken hT.weaken hx.weaken weights flags.bd_cols.weaken
    (fun _ => Weyl.wt_le _)

variable {p n d : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ F} {A : Fin n → Finset (ZMod p)}

private theorem sourceIdealRows_spec {n d : ℕ} {F : Type} [Field F] [NumberField F]
    {θ : Basis (Fin n) ℚ F} (x : WrittenLattice n d) (U : LatData F (Fin d))
    (hx : IsEncodingOf θ x U.lat) (i : Fin d) :
    span ℤ (Set.range fun j => θ.equivFun.symm (sourceIdealRows x i j)) =
      (U.ideal i : Submodule (RingOfIntegers F) F).restrictScalars ℤ := by
  ext t
  have h := hx.2.1 (Pi.single i t)
  change (Pi.single i t ∈ directSumOfIdeals U.ideal ↔ _) at h
  rw [mem_directSumOfIdeals] at h
  change t ∈ span ℤ (Set.range (idealVector θ x i)) ↔ t ∈ U.ideal i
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

set_option maxHeartbeats 1200000 in
/-- The generated rows decode to the actual weighted fractional ideal. -/
theorem writtenWeightIdeal_eq_of_table {n d : ℕ}
    {F : Type} [Field F] [NumberField F]
    {θ : Basis (Fin n) ℚ F} {T : Fin n → Fin n → Fin n → ℚ}
    (hT : IsMultiplicationTable θ T)
    (one : (span ℤ (Set.range (1 : Matrix (Fin n) (Fin n) ℚ))).map
      (θ.equivFun.symm.toLinearMap.restrictScalars ℤ) = (1 : Submodule (RingOfIntegers F) F).restrictScalars ℤ)
    (x : WrittenLattice n d) (U : LatData F (Fin d)) (hx : IsEncodingOf θ x U.lat)
    (w : Fin d → ℕ) :
    let written := writtenWeightIdeal T x w
    span ℤ (Set.range fun j : Fin n => θ.equivFun.symm (fun a => written.2 j a / written.1)) =
      ((idealPow U.ideal w : FractionalIdealOf F) : Submodule (RingOfIntegers F) F).restrictScalars ℤ := by
  let read := θ.equivFun.symm.toLinearMap.restrictScalars ℤ
  let Z := periodIdealList T ((weightIndices w).map (sourceIdealRows x))
  let R : Matrix (Fin n) (Fin n) ℚ := Matrix.of (rankBasis n Z)
  have ideals := periodIdealList_eq_of_table hT (weightIndices w) (sourceIdealRows x) U.ideal
    (fun i _ => sourceIdealRows_spec x U hx i) one
  have prod : ((weightIndices w).map U.ideal).prod = idealPow U.ideal w := by
    unfold weightIndices idealPow
    rw [Fin.prod_univ_def]
    suffices ∀ L : List (Fin d), ((L.flatMap fun j => List.replicate (w j) j).map U.ideal).prod =
        (L.map fun j => U.ideal j ^ w j).prod by exact this (List.finRange d)
    intro L
    induction L with
    | nil => rfl
    | cons a L ih =>
      rw [List.flatMap_cons, List.map_append, List.prod_append, List.map_replicate, List.prod_replicate,
        List.map_cons, List.prod_cons, ih]
  have dim : QCoord.dim (Fin n → ℚ) = n := by
    change Enumeration.card (Fin n) * 1 = n
    simp
  have rows : span ℤ (Set.range R) = Z :=
    span_rankBasis (periodIdealList_fg T _) ((finrank_le_qdim Z).trans dim.le)
  have decoded : (fun j : Fin n => θ.equivFun.symm (fun a => R.num j a / R.den)) = fun j => read (R j) := by
    funext j
    change θ.equivFun.symm (fun a => R.num j a / R.den) = θ.equivFun.symm (R j)
    apply congrArg θ.equivFun.symm
    funext a
    exact R.num_div_den j a
  change span ℤ (Set.range (fun j : Fin n => θ.equivFun.symm (fun a => R.num j a / R.den))) = _
  rw [decoded, Set.range_comp' (fun c : Fin n → ℚ => read c) R, ← Submodule.map_span, rows]
  exact ideals.trans (congrArg (fun J : FractionalIdealOf F =>
    (J : Submodule (RingOfIntegers F) F).restrictScalars ℤ) prod)

set_option maxHeartbeats 1200000 in
/-- The generated rows decode to the actual weighted fractional ideal. -/
theorem writtenWeightIdeal_eq (hz : IsPrimitiveRoot ζ p)
    (pres : IsPeriodPresentation ζ F θ A) (size : ∀ i, (A i).card = finrank F K)
    (x : WrittenLattice n d) (U : LatData F (Fin d)) (hx : IsEncodingOf θ x U.lat)
    (hd : 0 < d) (w : Fin d → ℕ) :
    let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
    let written := writtenWeightIdeal T x w
    span ℤ (Set.range fun j : Fin n => θ.equivFun.symm (fun a => written.2 j a / written.1)) =
      ((idealPow U.ideal w : FractionalIdealOf F) : Submodule (RingOfIntegers F) F).restrictScalars ℤ := by
  let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
  let read := θ.equivFun.symm.toLinearMap.restrictScalars ℤ
  let i : Fin d := ⟨0,hd⟩
  have one : (span ℤ (Set.range (1 : Matrix (Fin n) (Fin n) ℚ))).map read =
      (1 : Submodule (RingOfIntegers F) F).restrictScalars ℤ := by
    have base := RankOne.periodIdealPower_eq hz pres size (sourceIdealRows x i) (U.ideal i)
      (sourceIdealRows_spec x U hx i) 0
    simpa only [RankOne.periodIdealPower, List.replicate_zero, List.foldl_nil, pow_zero, FractionalIdeal.coe_one] using base
  exact writtenWeightIdeal_eq_of_table (periodMultiplicationTable_eq hz pres size) one x U hx w

end PrimeFiltration.OneField
