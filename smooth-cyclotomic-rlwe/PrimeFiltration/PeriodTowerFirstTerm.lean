import PrimeFiltration.PeriodExactVerticesCost
import PrimeFiltration.PeriodFirstTermSlope
import QL.P01.Approx.Rules

namespace PrimeFiltration.OneField

open QL QL.Approx Matrix Module NumberField

private theorem findPositive_spec {X : Type} (r : X → ℕ) (W : List X)
    (ordered : W.Pairwise (fun x y => r x < r y)) (existsPos : ∃ x ∈ W, 0 < r x) :
    ∃ y, W.find? (fun x => decide (0 < r x)) = some y ∧ y ∈ W ∧
      0 < r y ∧ ∀ x ∈ W, 0 < r x → r y ≤ r x := by
  induction W with
  | nil => simp at existsPos
  | cons a tail ih =>
    have both := List.pairwise_cons.1 ordered
    by_cases ha : 0 < r a
    · refine ⟨a, by simp [ha], by simp, ha, ?_⟩
      intro x hx _
      obtain rfl | mem := List.mem_cons.1 hx
      · rfl
      · exact (both.1 x mem).le
    · obtain ⟨z,hz,hp⟩ := existsPos
      have ztail : z ∈ tail := (List.mem_cons.1 hz).resolve_left (fun same => ha (same ▸ hp))
      obtain ⟨y,find,mem,pos,least⟩ := ih both.2 ⟨z,ztail,hp⟩
      refine ⟨y,by simpa [List.find?_cons, ha] using find,List.mem_cons_of_mem _ mem,pos,?_⟩
      intro x hx xpos
      exact least x ((List.mem_cons.1 hx).resolve_left (fun same => ha (same ▸ xpos))) xpos

variable {n δ : ℕ} {F : Type} [Field F] [NumberField F]
    {θ : Basis (Fin n) ℚ F} {U : HermitianLattice F (Fin δ)}

noncomputable def periodTowerFirstTerm (W : List (WrittenSaturated θ U)) :
    Option (WrittenSaturated θ U) := W.find? (fun x => decide (0 < x.rank))

theorem periodTowerFirstTerm_poly {Γ : Ctx} {n δ : Γ.ι → ℕ}
    {F : Γ.ι → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)]
    {θ : ∀ i, Basis (Fin (n i)) ℚ (F i)}
    {U : ∀ i, HermitianLattice (F i) (Fin (δ i))}
    {W : ∀ i, List (WrittenSaturated (θ i) (U i))}
    (hn : Poly Γ n) (hW : Poly Γ W) :
    Poly Γ fun i => periodTowerFirstTerm (W i) :=
  hW.list_find? ((Poly.const 0).nat_lt (writtenSaturated_rank_poly hn.weaken Poly.var)).decide

variable [IsTotallyReal F]

/-- Select the first positive-rank term of the written chain and verify its
least-position property among the exact terms. -/
theorem periodTowerFirstTerm_spec (W : List (WrittenSaturated θ U))
    (ordered : W.Pairwise (fun x y => x.rank < y.rank))
    (top : ⊤ ∈ chainOf WrittenSaturated.read W) (nonzero : (⊥ : U.Saturated) < ⊤)
    (terms : ∀ y ∈ W, U.degree.IsTerm y.read) :
    ∃ Y, periodTowerFirstTerm W = some Y ∧ Y ∈ W ∧ ⊥ < Y.read ∧
      ∀ X ∈ chainOf WrittenSaturated.read W, ⊥ < X → Y.read ≤ X := by
  have rank (x : WrittenSaturated θ U) : x.rank = U.degree.rk x.read := x.rank_eq
  obtain ⟨Z,hZ,read⟩ := mem_chainOf.1 top
  have positive (S : U.Saturated) (hS : ⊥ < S) : 0 < U.degree.rk S :=
    U.degree.rk_bot ▸ U.degree.rk_strictMono hS
  obtain ⟨Y,found,mem,pos,least⟩ := findPositive_spec WrittenSaturated.rank W ordered
    ⟨Z,hZ,(rank Z).symm ▸ (read.symm ▸ positive ⊤ nonzero)⟩
  have ynz : ⊥ < Y.read := by
    apply bot_lt_iff_ne_bot.2
    intro zero
    rw [rank, zero, U.degree.rk_bot] at pos
    omega
  refine ⟨Y,found,mem,ynz,?_⟩
  intro X hX hX0
  obtain ⟨x,hx,rfl⟩ := mem_chainOf.1 hX
  have le := least x hx ((rank x).symm ▸ positive x.read hX0)
  rw [rank, rank] at le
  rcases (terms Y mem).le_total (terms x hx) with h | h
  · exact h
  · by_contra bad
    have lt : x.read < Y.read := lt_of_le_of_ne h (fun e => bad e.ge)
    exact (U.degree.rk_strictMono lt).not_ge le

/-- The child polygon at one is precisely the first segment's slope. -/
theorem periodTowerFirstTerm_polygon (W : List (WrittenSaturated θ U))
    (bot : ⊥ ∈ chainOf WrittenSaturated.read W) (top : ⊤ ∈ chainOf WrittenSaturated.read W)
    (terms : ∀ y ∈ W, U.degree.IsTerm y.read)
    (Y : WrittenSaturated θ U) (mem : Y ∈ W) (ynz : ⊥ < Y.read)
    (first : ∀ X ∈ chainOf WrittenSaturated.read W, ⊥ < X → Y.read ≤ X) :
    U.polygonOf (chainOf WrittenSaturated.read W) 1 = U.degree.slope ⊥ Y.read := by
  have hY : 1 ≤ U.degree.rk Y.read := by
    have h := U.degree.rk_strictMono ynz
    rw [U.degree.rk_bot] at h
    exact h
  have r := U.degree.polygonOf_eq_of_isTerm bot top (fun X hX => by
    obtain ⟨x,hx,rfl⟩ := mem_chainOf.1 hX
    exact terms x hx) bot (mem_chainOf.2 ⟨Y,mem,rfl⟩) ynz first
    (g := 1) (by rw [U.degree.rk_bot]; decide) hY
  simpa only [U.degree.deg_bot, U.degree.rk_bot, Nat.cast_one, Nat.cast_zero, sub_zero,
    zero_add, one_mul] using r

end PrimeFiltration.OneField
