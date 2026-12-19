import PrimeFiltration.PeriodDegreeCorners
import Mathlib.Data.List.Dedup

namespace PrimeFiltration.OneField

open QL QL.P01 QL.Approx Matrix Module NumberField

/-- Select distinct written groups lying on vertices of the rational polygon,
in order of increasing rank. -/
noncomputable def writtenExactVertices {n δ : ℕ} {F : Type} [Field F] [NumberField F]
    {θ : Basis (Fin n) ℚ F} {U : HermitianLattice F (Fin δ)}
    (T : Fin n → Fin n → Fin n → ℚ) (H : WrittenCovariance (n := n) (r := δ))
    (W : List (WrittenSaturated θ U)) : List (WrittenSaturated θ U) := by
  classical
  let vertices := writtenDegreeCorners T H (W.map Subtype.val)
  exact ((W.filter fun Y => writtenDegreePoint T H Y.1 ∈ vertices).dedup).insertionSort
    (fun Y Z => Y.rank ≤ Z.rank)

private theorem writtenSaturated_read_injective {n δ : ℕ} {F : Type} [Field F] [NumberField F]
    {θ : Basis (Fin n) ℚ F} {U : HermitianLattice F (Fin δ)} :
    Function.Injective (WrittenSaturated.read : WrittenSaturated θ U → U.Saturated) := by
  intro X Y h
  have eq : X.1.map (periodReadTableau θ (Equiv.refl _)) = Y.1.map (periodReadTableau θ (Equiv.refl _)) := by
    rw [X.map_read,Y.map_read,h]
  have hinj : Function.Injective (periodReadTableau θ (Equiv.refl (Fin δ))) := by
    intro a b hab
    funext i
    exact θ.equivFun.symm.injective (congrFun hab i)
  apply Subtype.ext
  exact (Submodule.map_injective_of_injective hinj) eq

variable {p n δ : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ F} {A : Fin n → Finset (ZMod p)} [IsTotallyReal F]

set_option maxHeartbeats 2200000 in
theorem writtenExactVertices_spec_of_table {n δ : ℕ} {L : Type} [Field L] [NumberField L] [IsTotallyReal L]
    {β : Basis (Fin n) ℚ L} {T : Fin n → Fin n → Fin n → ℚ}
    (hT : IsMultiplicationTable β T) (hD : writtenPeriodDiscriminant T = (NumberField.discr L : ℚ))
    (x : WrittenLattice n δ) (U : HermitianLattice L (Fin δ)) (hx : IsEncodingOf β x U)
    (W : List (WrittenSaturated β U))
    (contains : ∀ Y, U.degree.IsTerm Y → Y ∈ chainOf WrittenSaturated.read W) :
    let out := writtenExactVertices T x.2 W
    (out.map WrittenSaturated.read).Pairwise (· < ·) ∧
      ∀ Y, Y ∈ out.map WrittenSaturated.read ↔ U.degree.IsTerm Y := by
  classical
  intro out
  let D := U.degree
  let S := chainOf WrittenSaturated.read W
  let point (Y : WrittenSaturated β U) := writtenDegreePoint T x.2 Y.1
  let V := writtenDegreeCorners T x.2 (W.map Subtype.val)
  let raw := (W.filter fun Y => point Y ∈ V).dedup
  have bot : ⊥ ∈ S := contains _ D.isTerm_bot
  have top : ⊤ ∈ S := contains _ D.isTerm_top
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (by
    rw [← Fintype.card_fin n, ← finrank_eq_card_basis β]
    exact finrank_pos)
  have rank (Y : WrittenSaturated β U) : (point Y).1 = D.rk Y.read :=
    (writtenDegreePoint_spec_of_table hT hD x U hx Y).1
  have degree (Y : WrittenSaturated β U) :
      ((point Y).2 : ℝ) = Real.exp (-(2*n*D.deg Y.read)) :=
    (writtenDegreePoint_spec_of_table hT hD x U hx Y).2
  have select (Y : WrittenSaturated β U) (hY : Y ∈ W) :
      point Y ∈ V ↔ D.IsTerm Y.read := by
    refine (writtenDegreeCorners_spec_of_table hT hD x U hx W bot top _).trans ?_
    rw [D.isTerm_iff_onVertex contains]
    constructor
    · rintro ⟨Z,_,z,e⟩
      have rankEq := congrArg Prod.fst e
      rw [rank,rank] at rankEq
      have degEq := congrArg (fun q : ℕ × ℚ => (q.2 : ℝ)) e
      change ((point Y).2 : ℝ) = ((point Z).2 : ℝ) at degEq
      rw [degree, degree] at degEq
      have log := neg_inj.1 (Real.exp_injective degEq)
      have same : D.deg Y.read = D.deg Z.read :=
        mul_left_cancel₀ (mul_pos two_pos hn).ne' log
      exact ⟨rankEq.symm ▸ z.1, by rw [same,rankEq]; exact z.2⟩
    · intro hy
      exact ⟨Y,hY,hy,rfl⟩
  have outEq : out = raw.insertionSort (fun Y Z => Y.rank ≤ Z.rank) := rfl
  have membership (Y : WrittenSaturated β U) : Y ∈ out ↔ Y ∈ W ∧ D.IsTerm Y.read := by
    rw [outEq, List.mem_insertionSort, List.mem_dedup, List.mem_filter]
    exact and_congr_right fun hY => by simpa only [decide_eq_true_eq] using select Y hY
  have sorted : out.Pairwise (fun Y Z => Y.rank ≤ Z.rank) := by
    rw [outEq]
    let cmp (Y Z : WrittenSaturated β U) := Y.rank ≤ Z.rank
    let : Std.Total cmp := ⟨fun a b => le_total a.rank b.rank⟩
    let : IsTrans (WrittenSaturated β U) cmp := ⟨fun _ _ _ => le_trans⟩
    exact List.pairwise_insertionSort cmp raw
  have nodup : out.Nodup := by
    rw [outEq]
    exact (List.perm_insertionSort _ _).nodup_iff.2 (List.nodup_dedup _)
  have ordered : out.Pairwise (fun y z => y.rank ≤ z.rank ∧ y ≠ z) :=
    List.pairwise_and_iff.2 ⟨sorted,nodup⟩
  refine ⟨List.pairwise_map.2 (ordered.imp_of_mem ?_),?_⟩
  · intro Y Z hy hz ⟨le,yne⟩
    have ty := (membership Y).1 hy |>.2
    have tz := (membership Z).1 hz |>.2
    have ne : Y.read ≠ Z.read := mt (fun hh => writtenSaturated_read_injective hh) yne
    rcases ty.le_total tz with a|a
    · exact lt_of_le_of_ne a ne
    · have lt := D.rk_strictMono (lt_of_le_of_ne a ne.symm)
      have bd : D.rk Y.read ≤ D.rk Z.read := by
        change moduleRank Y.read.1 ≤ moduleRank Z.read.1
        rw [← Y.rank_eq, ← Z.rank_eq]
        exact le
      exact False.elim (bd.not_gt lt)
  · intro Y
    constructor
    · intro hY
      obtain ⟨Z,hZ,rfl⟩ := List.mem_map.1 hY
      exact ((membership Z).1 hZ).2
    · intro hY
      obtain ⟨Z,hZ,rfl⟩ := mem_chainOf.1 (contains Y hY)
      exact List.mem_map_of_mem ((membership Z).2 ⟨hZ,hY⟩)

theorem writtenExactVertices_spec (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ F θ A)
    (size : ∀ i, (A i).card = finrank F K)
    (x : WrittenLattice n δ) (U : HermitianLattice F (Fin δ)) (hx : IsEncodingOf θ x U)
    (W : List (WrittenSaturated θ U))
    (contains : ∀ Y, U.degree.IsTerm Y → Y ∈ chainOf WrittenSaturated.read W) :
    let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
    let out := writtenExactVertices T x.2 W
    (out.map WrittenSaturated.read).Pairwise (· < ·) ∧
      ∀ Y, Y ∈ out.map WrittenSaturated.read ↔ U.degree.IsTerm Y :=
  writtenExactVertices_spec_of_table (periodMultiplicationTable_eq hz pres size)
    (writtenPeriodDiscriminant_eq hz pres size) x U hx W contains

end PrimeFiltration.OneField
