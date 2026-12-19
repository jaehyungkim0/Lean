import PrimeFiltration.PeriodFiltrationRowsCost

namespace PrimeFiltration.OneField

open QL QL.P01 QL.Approx Matrix Module NumberField

/-- Exact filtration postprocessing uses only the written groups. -/
noncomputable def writtenPeriodFiltrationRaw {n δ : ℕ}
    (T : Fin n → Fin n → Fin n → ℚ) (x : WrittenLattice n δ)
    (W : List (Submodule ℤ (Fin δ → Fin n → ℚ))) : List (List (List ℤ)) := by
  classical
  let vertices := writtenDegreeCorners T x.2 W
  let raw := (W.filter fun Y => writtenDegreePoint T x.2 Y ∈ vertices).dedup
  exact (raw.insertionSort (fun (Y Z : Submodule ℤ (Fin δ → Fin n → ℚ)) => finrank ℤ ↥Y / n ≤ finrank ℤ ↥Z / n)).map (writtenFiltrationRows x)

theorem writtenPeriodFiltrationRaw_eq {n δ : ℕ} {F : Type} [Field F] [NumberField F]
    {θ : Basis (Fin n) ℚ F} {U : HermitianLattice F (Fin δ)}
    (T : Fin n → Fin n → Fin n → ℚ) (x : WrittenLattice n δ)
    (W : List (WrittenSaturated θ U)) :
    writtenPeriodFiltrationRaw T x (W.map Subtype.val) = writtenPeriodFiltration T x W := by
  classical
  let vertices := writtenDegreeCorners T x.2 (W.map Subtype.val)
  let keep (Y : Submodule ℤ (Fin δ → Fin n → ℚ)) := decide (writtenDegreePoint T x.2 Y ∈ vertices)
  let raw := (W.filter fun Y => keep Y.1).dedup
  have filtered : (W.map Subtype.val).filter keep = (W.filter fun Y => keep Y.1).map Subtype.val := by
    exact List.filter_map
  have unique : ((W.map Subtype.val).filter keep).dedup = raw.map Subtype.val := by
    rw [filtered, List.dedup_map_of_injective Subtype.val_injective]
  have sorted :
      (raw.insertionSort (fun Y Z => Y.rank ≤ Z.rank)).map Subtype.val =
        (raw.map Subtype.val).insertionSort
          (fun (Y Z : Submodule ℤ (Fin δ → Fin n → ℚ)) => finrank ℤ ↥Y / n ≤ finrank ℤ ↥Z / n) :=
    List.map_insertionSort _ _ Subtype.val raw (fun _ _ _ _ => Iff.rfl)
  unfold writtenPeriodFiltrationRaw writtenPeriodFiltration writtenExactVertices
  change (((W.map Subtype.val).filter keep).dedup.insertionSort _).map _ = _
  rw [unique, ← sorted, List.map_map]
  rfl

set_option maxHeartbeats 1600000 in
theorem writtenPeriodFiltrationRaw_poly {Γ : Ctx} {n δ : Γ.ι → ℕ}
    {F : Γ.ι → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)]
    {θ : ∀ i, Basis (Fin (n i)) ℚ (F i)} {U : ∀ i, HermitianLattice (F i) (Fin (δ i))}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ} {x : ∀ i, WrittenLattice (n i) (δ i)}
    {W : ∀ i, List (Submodule ℤ (Fin (δ i) → Fin (n i) → ℚ))}
    (hn : PolyU Γ n) (hδ : PolyU Γ δ) (hT : Poly Γ T) (hx : Poly Γ x) (hW : Poly Γ W)
    (valid : ∀ i, ∃ V : List (WrittenSaturated (θ i) (U i)), V.map Subtype.val = W i) :
    Poly Γ fun i => writtenPeriodFiltrationRaw (T i) (x i) (W i) := by
  let V i := (valid i).choose
  have same i : (V i).map Subtype.val = W i := (valid i).choose_spec
  have hV : Poly Γ V := hW.of_enc fun i => by
    rw [← same i]
    induction V i with
    | nil => rfl
    | cons y ys ih =>
      change BinaryTree.cons (enc y.1) (enc (ys.map Subtype.val)) =
        BinaryTree.cons (enc y) (enc ys)
      exact congrArg (BinaryTree.cons (enc y.1)) ih
  exact (writtenPeriodFiltration_poly hn hδ hT hx hV).congr fun i => by
    rw [← same i, writtenPeriodFiltrationRaw_eq]

end PrimeFiltration.OneField
