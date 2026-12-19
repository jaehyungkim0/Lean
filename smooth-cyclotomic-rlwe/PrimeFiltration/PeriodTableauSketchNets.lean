import PrimeFiltration.PeriodCalculusAccept

namespace PrimeFiltration.OneField
open QL QL.Descent Matrix Module NumberField Finset
open scoped MatrixOrder

private theorem reindexComplexValue {I J : Type} [Fintype I] [Fintype J] (e : J ≃ I)
    (x : I → ℝ) (z : I → ℂ) : complexValue (x ∘ e) (z ∘ e) = complexValue x z := by
  simp only [complexValue_apply, castVec, dotProduct, Function.comp_apply]
  exact e.sum_comp (fun i => (x i : ℂ) * z i)

private theorem reindexComplexBilin {I J : Type} [Fintype I] [Fintype J] (e : J ≃ I)
    (B : Matrix I I ℝ) (z w : I → ℂ) :
    complexBilin (B.submatrix e e) (z ∘ e) (w ∘ e) = complexBilin B z w := by
  simp only [complexBilin_apply, ← Matrix.submatrix_map, bilin_apply]
  rw [Matrix.submatrix_mulVec_equiv, Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]
  exact comp_equiv_dotProduct_comp_equiv z _ e

variable {E : Type} [Field E] [NumberField E]
    {I J W α : Type} {κ : α → Type}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype W]
    [Fintype α] [LinearOrder α] [OrderBot α] [∀ a, Fintype (κ a)]
    {r s : ℕ}

/-- The intrinsic finite nets transport to the enumeration used by the
period sketch. A successful event bounds the original projection and lift. -/
theorem periodTableauSketchNets (C : Calculus E I J W α κ) (valid : C.Valid)
    (e : Fin r ≃ I) (B : Matrix I I E) (symmetric : B.IsSymm)
    (b ρ : ℚ) {cap tol : ℝ}
    (hcap : 0 ≤ cap) (htol : 0 ≤ tol)
    (capOK : cap * 2^C.t ≤ (ρ : ℝ)) (tolOK : C.cStar * tol ≤ (b : ℝ) / 2^5) :
    ∃ Z : Place E → Finset (Fin r → ℂ),
      ∃ pairs : Place E → Finset ((Fin r → ℂ) × (Fin r → ℂ)),
        (∀ v, (Z v).card ≤ 3 * C.nZ) ∧ (∀ v, (pairs v).card ≤ 3 * C.nZ) ∧
        (∀ v, ∀ z ∈ Z v, hermitianProduct ((C.L.T.map v).submatrix e e) z = 1) ∧
        (∀ v, ∀ z ∈ pairs v, hermitianProduct ((C.L.T.map v).submatrix e e) z.1 = 1 ∧
          hermitianProduct ((C.L.T.map v).submatrix e e) z.2 = 1) ∧
        (∀ v, ∀ z ∈ pairs v, z.1 ∈ Z v ∧ z.2 ∈ Z v) ∧
        (∀ f : Fin s → Fin r → E, SketchEvent
          (fun v : Place E => (B.map v).submatrix e e) Z pairs (cap^2) tol
          (fun v l => atPlace v (f l)) →
          let g (l : Fin s) := f l ∘ e.symm
          let empirical := (s : E)⁻¹ • ∑ l, sqf (g l)
          AbsLe (C.proj (B - empirical)) (((b / 2^5 : ℚ) : E) • C.L.T) ∧
            ∀ l, AbsLe (C.lift₀ (g l)) ((ρ : E) • C.L'.T)) := by
  classical
  obtain ⟨Z₀, hZ, net⟩ := valid.net.exists_points
  choose P₀ pCard pUnit low using valid.low
  let label (z : I → ℂ) : Fin r → ℂ := z ∘ e
  let labelPair := Prod.map label label
  let pairs v := (P₀ v).image labelPair
  let Z v := (Z₀ v).image label ∪ ((pairs v).image Prod.fst ∪ (pairs v).image Prod.snd)
  have pairCard (v : Place E) : (pairs v).card ≤ C.nZ := Finset.card_image_le.trans (pCard v)
  have zCard (v : Place E) : (Z v).card ≤ 3 * C.nZ := by
    have base : ((Z₀ v).image label).card ≤ C.nZ :=
      Finset.card_image_le.trans (by exact_mod_cast (hZ v).2)
    have fst := (Finset.card_image_le (f := Prod.fst) (s := pairs v)).trans (pairCard v)
    have snd := (Finset.card_image_le (f := Prod.snd) (s := pairs v)).trans (pairCard v)
    have union := Finset.card_union_le ((Z₀ v).image label) ((pairs v).image Prod.fst ∪ (pairs v).image Prod.snd)
    have endpoints := Finset.card_union_le ((pairs v).image Prod.fst) ((pairs v).image Prod.snd)
    change (Z v).card ≤ _ at union
    omega
  have pairUnit (v : Place E) (z) (hz : z ∈ pairs v) :
      hermitianProduct ((C.L.T.map v).submatrix e e) z.1 = 1 ∧
        hermitianProduct ((C.L.T.map v).submatrix e e) z.2 = 1 := by
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hz
    exact ⟨(hermitianProduct_submatrix (C.L.T.map v) q.1 e).trans (pUnit v q hq).1,
      (hermitianProduct_submatrix (C.L.T.map v) q.2 e).trans (pUnit v q hq).2⟩
  have zUnit (v : Place E) (z : Fin r → ℂ) (hz : z ∈ Z v) :
      hermitianProduct ((C.L.T.map v).submatrix e e) z = 1 := by
    rcases Finset.mem_union.mp hz with hz | hz
    · obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hz
      exact (hermitianProduct_submatrix (C.L.T.map v) q e).trans (C.L.unit v q ((hZ v).1 hq))
    · rcases Finset.mem_union.mp hz with hz | hz
      · obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hz
        exact (pairUnit v q hq).1
      · obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hz
        exact (pairUnit v q hq).2
  have included (v : Place E) (z) (hz : z ∈ pairs v) : z.1 ∈ Z v ∧ z.2 ∈ Z v :=
    ⟨Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hz)),
      Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hz))⟩
  refine ⟨Z, pairs, zCard, fun v => (pairCard v).trans (by omega), zUnit, pairUnit, included, ?_⟩
  intro f event
  let g (l : Fin s) := f l ∘ e.symm
  let A : Matrix I I E := (s : E)⁻¹ • ∑ l, sqf (g l)
  have gEq (v : Place E) (l : Fin s) : atPlace v (f l) = atPlace v (g l) ∘ e := by
    funext q
    simp only [atPlace_apply, Function.comp_apply, g, Equiv.symm_apply_apply]
  have Asymm : A.IsSymm := by
    apply Matrix.ext
    intro j k
    simp only [A, transpose_apply, Matrix.smul_apply, Matrix.sum_apply, sqf, vecMulVec_apply]
    congr 1
    exact Finset.sum_congr rfl fun l _ => mul_comm (g l k) (g l j)
  have Amap (v : Place E) : (A.map v).submatrix e e = (s : ℝ)⁻¹ • ∑ l, sqf (atPlace v (f l)) := by
    apply Matrix.ext
    intro j k
    simp [A, g, Function.comp_apply, atPlace_apply, sqf, Matrix.sum_apply, vecMulVec_apply]
  have approx (v : Place E) (z) (hz : z ∈ P₀ v) :
      ‖complexBilin ((B - A).map v) z.1 z.2‖ ≤ tol := by
    have transformed := event.2 v (labelPair z) (Finset.mem_image_of_mem _ hz)
    have eq : ((B - A).map v).submatrix e e =
        (B.map v).submatrix e e - (s : ℝ)⁻¹ • ∑ l, sqf (atPlace v (f l)) := by
      rw [Matrix.map_sub _ (map_sub v)]
      change (B.map v).submatrix e e - (A.map v).submatrix e e = _
      rw [Amap v]
    rw [← reindexComplexBilin e]
    rw [eq, ← neg_sub, map_neg, Pi.neg_apply, Pi.neg_apply, norm_neg]
    exact transformed
  refine ⟨?_, fun l => net cap ρ (g l) hcap capOK fun v q hq => ?_⟩
  · apply (absLe_iff_normLe C.L.totPos (valid.mem_space.1 (valid.proj_mem _))).2
    intro v
    exact (low v (B - A) (valid.mem_space.2 (symmetric.sub Asymm)) tol htol (approx v)).mono
      (by exact_mod_cast tolOK)
  · have hq' : label q ∈ Z v := Finset.mem_union_left _ (Finset.mem_image_of_mem _ hq)
    have small := event.1 v l (label q) hq'
    change ‖complexValue (atPlace v (f l)) (q ∘ e)‖^2 ≤ cap^2 at small
    rw [gEq v l, reindexComplexValue] at small
    exact le_of_sq_le_sq small hcap

end PrimeFiltration.OneField
