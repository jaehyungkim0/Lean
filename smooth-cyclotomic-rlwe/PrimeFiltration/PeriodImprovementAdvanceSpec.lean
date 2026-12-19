import PrimeFiltration.PeriodImprovementAdvanceRelation
import PrimeFiltration.PeriodImprovementNormalizeSpec
import PrimeFiltration.PeriodImprovementCutState
import PrimeFiltration.PeriodImprovementEndpointWitness

namespace PrimeFiltration.OneField

open QL QL.P01 QL.Shape QL.Square QL.Descent Matrix NumberField Module

variable {n r u δ g j p Θ D : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {E : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ E} {A : Fin n → Finset (ZMod p)} [IsTotallyReal E]
    [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]

set_option maxHeartbeats 2600000 in
theorem writtenImprovementAdvanceTrial_correct (hz : IsPrimitiveRoot ζ p)
    (pres : IsPeriodPresentation ζ E θ A) (size : ∀ i, (A i).card = finrank E K)
    (realField : ∀ w : E →+* ℂ, ∃ v : E →+* ℝ, w = Complex.ofRealHom.comp v)
    (x : WrittenLattice n δ) (U : LatData E (Fin δ)) (hx : IsEncodingOf θ x U.lat)
    (v₀ : Place E) (hg : g ∈ Set.Ioo 0 δ) (hj : 2 ≤ j) (bound : r*n ≤ D)
    (e : Fin r ≃ SST ((2*j) • ω δ g)) (f : Fin u ≃ SST (j • ω δ g))
    (q G : WrittenCovariance (n := n) (r := r)) (χ : Fin r → Fin n → ℚ)
    {s a₀ : ℚ} (hs : 0 < s) (ha₀ : 1 ≤ a₀) (haΘ : a₀ ≤ Θ)
    (pol : IsPow2 (Θ : ℚ)) (large : 264 ≤ Θ)
    (axisBudget : 2048*(p : ℝ)^2*(finrank ℚ E : ℝ)^2 ≤ 9*(Θ : ℝ))
    (tailBudget : let C := calculus U hg j
      2^(2*C.t)*Real.log (80*(finrank ℚ E : ℝ)*C.nZ)*
        (128*(p : ℝ)^2*(finrank ℚ E : ℝ)^2) ≤ Θ)
    (quadric : PeriodQuadricResult (calculus U hg j) Θ (periodQuadricLevel Θ s) (periodQuadricCenterScale Θ s)
      (fun i => θ.equivFun.symm (χ (e.symm i))) (decodeTableauForm θ e q) (decodeTableauForm θ e G))
    (T : WrittenCovariance (n := n) (r := r))
    (Teq : decodeTableauForm θ e T = (calculus U hg j).L.T)
    (X : WrittenImprovementState n r) (fg : X.FG)
    (J : Submodule E (SST ((2*j) • ω δ g) → E))
    (decode : X.map (periodReadTableau θ e) = ((calculus U hg j).L.intersection J).restrictScalars ℤ)
    {xDeg : ℚ} (dx : 0 < xDeg) (ans : AllowedAnswers (WrittenImprovementSig n)) :
    let C := calculus U hg j
    let read := periodReadTableau θ e
    let H := Metric.ofE _ (periodImprovementLinePositive (by omega : 0 < Θ) hs quadric)
    (writtenImprovementAdvanceTrial (hg := hg) p Θ (writeCells A) x e f a₀ s xDeg T q G χ X).Sure ans
      (fun out => ∀ (z : WrittenImprovementState n r ⊕ WrittenImprovementResult n r), z ∈ out → z.elim
        (fun (Y : WrittenImprovementState n r) => Y.FG ∧ n < finrank ℤ Y ∧ finrank ℤ Y < finrank ℤ X ∧
          (∃ J' ≤ J, Y.map read = (C.L.intersection J').restrictScalars ℤ) ∧
          ∀ y ∈ X.map read, y ≠ 0 → 0 < H.degree (C.L.line y).1 → y ∈ Y.map read)
        (Sum.elim
          (fun (c : WrittenNormalizedMajorant n r) => C.L.IsMajorized ⟨decodeTableauForm θ e c.1, decodeTableauForm θ e c.2.1, c.2.2⟩ ∧
            c.2.2 = s/(Θ : ℚ)^2)
          (fun y => read y ≠ 0 ∧ C.Pure (read y) ∧ Real.log xDeg ≤ 2*C.L.metric.degree (C.L.line (read y)).1))) := by
  classical
  intro C read H out run z hz'
  obtain ⟨raw, rawOut, post⟩ := writtenImprovementAdvanceTrial_out p Θ (writeCells A) x e f
    a₀ s xDeg T q G χ X ans (Option.mem_def.mp hz' ▸ run)
  have sound := writtenImprovementTrial_correct hz pres size realField x U hx v₀
    hg hj bound e f q G χ hs ha₀ haΘ pol large axisBudget tailBudget quadric X ans
  have rawSound := sound (some raw) rawOut raw (by simp)
  let table := periodMultiplicationTable p (fun a => (A a).image ZMod.val)
  unfold writtenImprovementAdvance at post
  rw [readPeriodCells_write] at post
  cases raw with
  | inl c =>
    have eq := Option.some.inj post
    subst z
    exact ⟨writtenImprovementNormalize_spec hz pres size realField e C.L T c.1 c.2.1 Teq
      c.2.2 (s/(Θ : ℚ)^2) rawSound.2 rawSound.1,rfl⟩
  | inr Y =>
    have yfg : Y.FG := fg.of_le rawSound.1
    obtain ⟨J', le, exactCut⟩ := writtenImprovementTrial_cut_state hz pres size e f x a₀ s q G χ
      C.L.toHermitianLattice X J decode ans rawOut
    change (if n < finrank ℤ Y ∧ finrank ℤ Y < finrank ℤ X then some (.inl Y)
      else (writtenImprovementEndpointTest (hg := hg) e table T Y xDeg).map
        (fun y => .inr (.inr y))) = some z at post
    split at post
    · rename_i smaller
      have eq := Option.some.inj post
      subst z
      exact ⟨yfg,smaller.1,smaller.2,⟨J',le,exactCut⟩,fun y hy ne pos => (rawSound.2 y hy ne pos).1⟩
    · obtain ⟨y, pass, eq⟩ := Option.map_eq_some_iff.1 post
      subst z
      have same : y = writtenImprovementLineRow Y := by
        dsimp only [writtenImprovementEndpointTest] at pass
        split at pass
        · exact (Option.some.inj pass).symm
        · contradiction
      subst y
      have metric : C.L.metric.Over (decodeTableauForm θ e T) := by rw [Teq]; exact C.L.over
      have ⟨rank, pure, degree⟩ :=
        (writtenImprovementEndpointTest_iff hz pres size U hg v₀ e T metric J' Y yfg dx exactCut).1 pass
      have hn : 0 < n := by
        rw [← Fintype.card_fin n, ← finrank_eq_card_basis θ]
        exact finrank_pos
      have writtenRank := periodImprovementRank_eq θ e Y (C.L.intersection J') exactCut
      rw [show moduleRank (C.L.intersection J') = finrank E J' from C.L.rk_saturatedCut J', rank, one_mul] at writtenRank
      obtain ⟨row, ne⟩ := writtenImprovementLineRow_mem Y yfg (by rw [writtenRank]; exact hn)
      let u := read (writtenImprovementLineRow Y)
      have nonzero : u ≠ 0 := fun h => ne (periodReadTableau_injective θ e (h.trans read.map_zero.symm))
      have mem : u ∈ Y.map read := ⟨_,row,rfl⟩
      rw [exactCut] at mem
      have jMem := (HermitianLattice.mem_intersection C.L.toHermitianLattice |>.1 mem).2
      have span : Submodule.span E {u} = J' := Submodule.eq_of_le_of_finrank_le
        ((Submodule.span_singleton_le_iff_mem _ _).2 jMem) (by rw [rank, finrank_span_singleton nonzero])
      refine ⟨nonzero,pure,?_⟩
      change Real.log xDeg ≤ 2*C.L.metric.degree (C.L.intersection (Submodule.span E {u}))
      rwa [span]

end PrimeFiltration.OneField
