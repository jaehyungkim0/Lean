import PrimeFiltration.PeriodSketchProgram
import QL.P01.DescentSetup.Calculus
import QL.P01.Round.Rounding

namespace PrimeFiltration.OneField
open QL QL.Descent Module NumberField Matrix Finset ProbabilityTheory
open scoped MatrixOrder

variable {p n r u d : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ F} {A : Fin n → Finset (ZMod p)}
    {α : Type} {ι : α → Type} [Fintype α] [LinearOrder α] [OrderBot α] [∀ a, Fintype (ι a)]

private theorem sketch_test_of_event {s : ℕ}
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

set_option maxHeartbeats 600000 in
/-- With the numerical budgets for a valid descent calculus, the failure
bound applies to the actual exact checks on the written trial output. -/
theorem precisionPeriodTrial_not_accept {s : ℕ}
    (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ F θ A)
    (size : ∀ i, (A i).card = finrank F K)
    (realField : ∀ w : F →+* ℂ, ∃ v : F →+* ℝ, w = Complex.ofRealHom.comp v)
    (v₀ : Place F) (C : Calculus F (Fin r) (Fin u) (Fin d) α ι) (valid : C.Valid)
    (P : Matrix (Fin r × Fin r) (Fin r × Fin r) (Fin n → ℚ))
    (L : Matrix (Fin u × Fin u) (Fin r) (Fin n → ℚ))
    (B cap : Matrix (Fin r) (Fin r) (Fin n → ℚ))
    (liftCap : Matrix (Fin u) (Fin u) (Fin n → ℚ))
    (q Q : ℕ) (hQ : 0 < Q) (hs : 0 < s) (b ρ : ℚ) {G H loss ε : ℝ}
    (hG : 0 ≤ G) (hH : 0 ≤ H) (hLoss : 0 ≤ loss)
    (hb : 0 < b) (hε : 0 < ε) (hε4 : ε ≤ 4)
    (project : (P.map θ.equivFun.symm)ᵀ = C.projMat)
    (lift : ∀ x : Fin r → F, Matrix.ofPairs (L.map θ.equivFun.symm *ᵥ x) = C.lift₀ x)
    (projectCap : cap.map θ.equivFun.symm = (((b / 2^5 : ℚ) : F) • C.L.T))
    (liftCap_eq : liftCap.map θ.equivFun.symm = (ρ : F) • C.L'.T)
    (psd : ∀ v : Place F, ((B.map θ.equivFun.symm).map v).PosSemidef)
    (upper : ∀ v : Place F, ((B.map θ.equivFun.symm).map v) ≤ (b : ℝ) • C.L.T.map v)
    (diag : ∀ v : Place F, ∀ j, (b : ℝ) * (C.L.T.map v) j j ≤ G)
    (capOK : (H + loss) * 2^C.t ≤ (ρ : ℝ))
    (tolOK : C.cStar * (√2 * ε * b + loss * (2 * H + loss)) ≤ (b : ℝ) / 2^5)
    (evalBound : ∀ v : Place F, ∀ z, hermitianProduct (C.L.T.map v) z = 1 →
      ((p : ℝ) * ((n : ℝ) * ((2⁻¹ : ℝ)^q * (√((r : ℝ)*G) + r) +
        2 * ((r : ℝ) * (2⁻¹ : ℝ)^q))) + (p : ℝ) / (2 * Q)) * (∑ j, ‖z j‖) ≤ loss) :
    let tables := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
    let trial := precisionPeriodTrial p q Q s (writeCells A) B
    (PMF.uniformOfFintype (Fin s → Fin trial.1 → Bool)).prob
      {bits | ¬ periodSketchAccept tables P L B cap liftCap (trial.2 bits)} ≤
      2 * Fintype.card (Fin n) * ((3 * C.nZ : ℕ) : ℝ) * s * Real.exp (-(H^2) / (4 * (b : ℝ))) +
        4 * Fintype.card (Fin n) * ((3 * C.nZ : ℕ) : ℝ) * Real.exp (-(ε^2 * s) / 32) := by
  classical
  let read := θ.equivFun.symm
  have symmetric : (B.map read).IsSymm := by
    apply Matrix.ext
    intro i j
    apply v₀.injective
    change ((B.map read).map v₀) j i = ((B.map read).map v₀) i j
    simpa only [star_trivial] using (psd v₀).isHermitian.apply i j
  have br : (0 : ℝ) < b := by exact_mod_cast hb
  obtain ⟨Z, pairs, card, pairCard, unit, pairUnit, included, implies⟩ :=
    sketch_test_of_event (s := s) C valid (B.map read) symmetric b ρ
      (add_nonneg hH hLoss) (by positivity) capOK tolOK
  obtain ⟨places, tail, _⟩ := precisionPeriodTrial_failure hz pres size realField v₀ B psd q Q hQ hs
    (fun v => C.L.T.map v) hG hH hLoss br hε hε4 upper diag Z pairs (3 * C.nZ) card pairCard
    unit pairUnit included (fun v z hz => evalBound v z (unit v z hz))
  let tables := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
  let trial := precisionPeriodTrial p q Q s (writeCells A) B
  refine le_trans ?_ tail
  apply PMF.pr_mono
  intro bits reject event
  apply reject
  let f (l : Fin s) (j : Fin r) := read (trial.2 bits l j)
  have event' : SketchEvent (fun v : Place F => (B.map read).map v) Z pairs ((H + loss)^2)
      (√2 * ε * b + loss * (2*H + loss)) (fun v l => atPlace v (f l)) := by
    have row_eq (v : Place F) (l : Fin s) : atPlace v (f l) =
        readFun θ v ((precisionPeriodTrial p q Q s (writeCells A) B).2 bits l) := by
      funext j
      rfl
    refine ⟨?_, ?_⟩
    · intro v l z hz
      have atW := event.1 (places.symm v) l z
      simpa only [Function.comp_apply, Equiv.apply_symm_apply, row_eq] using
        atW (by simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hz)
    · intro v z hz
      have atW := event.2 (places.symm v) z
      simpa only [Function.comp_apply, Equiv.apply_symm_apply, row_eq] using
        atW (by simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hz)
  have passed := implies f event'
  have iff : periodSketchAccept tables P L B cap liftCap (trial.2 bits) ↔ _ :=
    periodSketchAccept_iff hz pres size realField P L B cap liftCap (trial.2 bits)
  apply iff.2
  rw [project, projectCap, liftCap_eq]
  change AbsLe (C.proj _) _ ∧ _
  exact ⟨passed.1, fun l => (lift (f l)).symm ▸ passed.2 l⟩

end PrimeFiltration.OneField
