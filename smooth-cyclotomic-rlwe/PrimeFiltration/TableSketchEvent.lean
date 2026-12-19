import PrimeFiltration.PrimePowerSketchAccept
import PrimeFiltration.PeriodSketchHalf

namespace PrimeFiltration

open QL QL.Descent Module NumberField Matrix Finset ProbabilityTheory Real OneField
open scoped MatrixOrder

/-- Finite-net bounds imply the exact projection and lift tests. -/
theorem tableSketch_test_of_event {F : Type} [Field F] [NumberField F]
    {r u d s : ℕ} {α : Type} {ι : α → Type}
    [Fintype α] [LinearOrder α] [OrderBot α] [∀ a, Fintype (ι a)]
    (C : Calculus F (Fin r) (Fin u) (Fin d) α ι) (valid : C.Valid)
    (B : Matrix (Fin r) (Fin r) F) (symmetric : B.IsSymm)
    (b ρ : ℚ) {cap tol : ℝ}
    (hcap : 0 ≤ cap) (htol : 0 ≤ tol)
    (capOK : cap * 2^C.t ≤ (ρ : ℝ)) (tolOK : C.cStar * tol ≤ (b : ℝ) / 2^5) :
    ∃ Z : Place F → Finset (Fin r → ℂ),
      ∃ pairs : Place F → Finset ((Fin r → ℂ) × (Fin r → ℂ)),
        (∀ v, (Z v).card ≤ 3 * C.nZ) ∧ (∀ v, (pairs v).card ≤ 3 * C.nZ) ∧
        (∀ v, ∀ z ∈ Z v, hermitianProduct (C.L.T.map v) z = 1) ∧
        (∀ v, ∀ z ∈ pairs v, hermitianProduct (C.L.T.map v) z.1 = 1 ∧
          hermitianProduct (C.L.T.map v) z.2 = 1) ∧
        (∀ v, ∀ z ∈ pairs v, z.1 ∈ Z v ∧ z.2 ∈ Z v) ∧
        (∀ f : Fin s → Fin r → F, SketchEvent (fun v : Place F => B.map v) Z pairs (cap^2) tol (fun v l => atPlace v (f l)) →
          let empirical := (s : F)⁻¹ • ∑ l, sqf (f l)
          AbsLe (C.proj (B - empirical)) (((b / 2^5 : ℚ) : F) • C.L.T) ∧
            ∀ l, AbsLe (C.lift₀ (f l)) ((ρ : F) • C.L'.T)) := by
  classical
  obtain ⟨Z₀, hZ, net⟩ := valid.net.exists_points
  choose pairs pairCard pairUnit low using valid.low
  let Z v := Z₀ v ∪ ((pairs v).image Prod.fst ∪ (pairs v).image Prod.snd)
  have baseCard (v : Place F) : (Z₀ v).card ≤ C.nZ := by exact_mod_cast (hZ v).2
  have zCard (v : Place F) : (Z v).card ≤ 3 * C.nZ := by
    have fst := (Finset.card_image_le (f := Prod.fst) (s := pairs v)).trans (pairCard v)
    have snd := (Finset.card_image_le (f := Prod.snd) (s := pairs v)).trans (pairCard v)
    have union := Finset.card_union_le (Z₀ v) ((pairs v).image Prod.fst ∪ (pairs v).image Prod.snd)
    have endpoints := Finset.card_union_le ((pairs v).image Prod.fst) ((pairs v).image Prod.snd)
    change (Z v).card ≤ _ at union
    have base := baseCard v
    omega
  have zUnit (v : Place F) (z : Fin r → ℂ) (hz : z ∈ Z v) :
      hermitianProduct (C.L.T.map v) z = 1 := by
    rcases Finset.mem_union.mp hz with hz | hz
    · exact C.L.unit v z ((hZ v).1 hz)
    · rcases Finset.mem_union.mp hz with hz | hz
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
        exact (pairUnit v x hx).1
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
        exact (pairUnit v x hx).2
  have included (v : Place F) (z : (Fin r → ℂ) × (Fin r → ℂ)) (hz : z ∈ pairs v) :
      z.1 ∈ Z v ∧ z.2 ∈ Z v := by
    exact ⟨Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hz)),
      Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hz))⟩
  refine ⟨Z, pairs, zCard, fun v => (pairCard v).trans (by omega), zUnit, pairUnit, included, ?_⟩
  intro f event
  let E : Matrix (Fin r) (Fin r) F := (s : F)⁻¹ • ∑ l, sqf (f l)
  have Esymm : E.IsSymm := by
    show Eᵀ = E
    apply Matrix.ext
    intro j k
    simp only [E, transpose_apply, Matrix.smul_apply, Matrix.sum_apply, sqf, vecMulVec_apply]
    congr 1
    exact Finset.sum_congr rfl fun l _ => mul_comm (f l k) (f l j)
  have Emapped (v : Place F) : E.map v = (s : ℝ)⁻¹ • ∑ l, sqf (atPlace v (f l)) := by
    ext j k
    simp [E, atPlace_apply, sqf, Matrix.sum_apply, vecMulVec_apply]
  have residual (v : Place F) (z : (Fin r → ℂ) × (Fin r → ℂ)) (hz : z ∈ pairs v) :
      ‖complexBilin ((B - E).map v) z.1 z.2‖ ≤ tol := by
    rw [Matrix.map_sub _ (map_sub v), Emapped, ← neg_sub, map_neg, Pi.neg_apply, Pi.neg_apply, norm_neg]
    exact event.2 v z hz
  have approx : AbsLe (C.proj (B - E)) (((b/2^5 : ℚ) : F) • C.L.T) := by
    apply (absLe_iff_normLe C.L.totPos (valid.mem_space.1 (valid.proj_mem _))).2
    intro v
    exact (low v (B - E) (valid.mem_space.2 (symmetric.sub Esymm)) tol htol (residual v)).mono
      (by exact_mod_cast tolOK)
  refine ⟨approx, fun l => net cap ρ (f l) hcap capOK fun v z hz => ?_⟩
  exact le_of_sq_le_sq (event.1 v l z (Finset.mem_union_left _ hz)) hcap

end PrimeFiltration
