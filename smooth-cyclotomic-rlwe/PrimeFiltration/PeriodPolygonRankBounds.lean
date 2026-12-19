import PrimeFiltration.PeriodPolygonHeightCost

namespace PrimeFiltration.OneField

open QL QL.P01 QL.Approx Matrix Module NumberField Real

private theorem lastLe_rank_le (P : List (ℕ × ℚ)) (g δ : ℕ)
    (hP : ∀ a ∈ P, a.1 ≤ δ) :
    (lastLe P g).1 ≤ δ := by
  unfold lastLe
  generalize eq : (P.filter (fun a => a.1 ≤ g)).argmax Prod.fst = o
  cases o with
  | none => simp
  | some a =>
    have here : a ∈ (P.filter (fun b => b.1 ≤ g)).argmax Prod.fst := by rw [eq]; simp
    exact hP a (List.mem_of_mem_filter (List.argmax_mem here))

private theorem firstGt_rank_le (P : List (ℕ × ℚ)) (g δ : ℕ)
    (hP : ∀ a ∈ P, a.1 ≤ δ) :
    (firstGt P g).1 ≤ δ := by
  unfold firstGt
  generalize eq : (P.filter (fun a => g < a.1)).argmin Prod.fst = o
  cases o with
  | none => simp
  | some a =>
    have here : a ∈ (P.filter (fun b => g < b.1)).argmin Prod.fst := by rw [eq]; simp
    exact hP a (List.mem_of_mem_filter (List.argmin_mem here))

/-- Rank bounds of the polygon follow from vertex containment in the
written candidate list and actual ranks of the saturated terms. -/
theorem writtenDegreeCorners_rank_le {n δ : ℕ} {F : Type} [Field F] [NumberField F]
    {θ : Basis (Fin n) ℚ F} {U : HermitianLattice F (Fin δ)}
    (T : Fin n → Fin n → Fin n → ℚ) (x : WrittenLattice n δ)
    (W : List (WrittenSaturated θ U)) (a : ℕ × ℚ)
    (ha : a ∈ writtenDegreeCorners T x.2 (W.map Subtype.val)) : a.1 ≤ δ := by
  have hm := List.mem_of_mem_filter ha
  obtain ⟨Y,hY,eq⟩ := List.mem_map.1 hm
  obtain ⟨Z,_,rfl⟩ := List.mem_map.1 hY
  subst a
  change WrittenSaturated.rank Z ≤ δ
  rw [WrittenSaturated.rank_eq]
  simpa using moduleRank_le_card (WrittenSaturated.read Z).1

theorem periodPolygonHeight_bounded_of_rank {Γ : Ctx} {n δ g : Γ.ι → ℕ}
    {P : Γ.ι → List (ℕ × ℚ)}
    (hP : Poly Γ P) (hg : Poly Γ g) (gBound : PBd Γ g) (hδ : PBd Γ δ)
    (ranks : ∀ i a, a ∈ P i → a.1 ≤ δ i) :
    PBdR Γ fun i => heightAt (n i) (P i) (g i) :=
  periodPolygonHeight_bounded hP hg gBound
    (hδ.of_le fun i => lastLe_rank_le (P i) (g i) (δ i) (ranks i))
    (hδ.of_le fun i => firstGt_rank_le (P i) (g i) (δ i) (ranks i))

end PrimeFiltration.OneField
