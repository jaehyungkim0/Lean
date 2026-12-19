import PrimeFiltration.PeriodImprovementFlagCutCost
import PrimeFiltration.PeriodWrittenCarrier
import PrimeFiltration.PeriodImprovementEndpoint

namespace PrimeFiltration.OneField

open QL QL.P01 QL.Descent QL.Shape QL.Square QL.Maps QL.Weyl Matrix Module NumberField

/-- Recover the original saturated sublattice from an accepted pure row. -/
noncomputable def writtenImprovementFlag {n r δ g j : ℕ} (hg : g ∈ Set.Ioo 0 δ)
    (T : Fin n → Fin n → Fin n → ℚ) (x : WrittenLattice n δ)
    (e : Fin r ≃ SST ((2*j) • ω δ g)) (y : Fin r → Fin n → ℚ) :
    Submodule ℤ (Fin δ → Fin n → ℚ) :=
  writtenFlagCut T (writtenLatticeCarrier x) (writtenFlagRatios hg.2.le T e y)

theorem writtenImprovementFlag_poly {Γ : Ctx} {n δ g j : Γ.ι → ℕ}
    (hg : ∀ i, g i ∈ Set.Ioo 0 (δ i))
    (hn : PolyU Γ n) (hδ : PolyU Γ δ) (hg' : Poly Γ g) (hj : PolyU Γ j)
    (roomBound : PBd Γ fun i => room (δ i) (2*j i))
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {x : ∀ i, WrittenLattice (n i) (δ i)}
    {y : ∀ i, Fin (Enumeration.card (SST ((2*j i) • ω (δ i) (g i)))) → Fin (n i) → ℚ}
    (hT : Poly Γ T) (hx : Poly Γ x) (hy : Poly Γ y) :
    Poly Γ fun i => writtenImprovementFlag (hg i) (T i) (x i)
      (Enumeration.equiv (SST ((2*j i) • ω (δ i) (g i)))) (y i) := by
  have hm : PolyU Γ fun i => 2*j i := (Poly.un_const 2).un_mul hj
  have flags := Flags.power hδ hg' hm.toPoly roomBound (fun _ => le_rfl)
  have ratios := writtenFlagRatios_poly flags (fun i => (hg i).2.le) hn hm.toPoly hg' hT hy
  exact writtenFlagCut_poly flags hn hg' hT (writtenLatticeCarrier_poly hn hδ hx)
    (fun i => writtenLatticeCarrier_fg (x i)) ratios

variable {n r δ g j p : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {E : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ E} {A : Fin n → Finset (ZMod p)}
    [IsTotallyReal E] [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]

set_option maxHeartbeats 1400000 in
theorem writtenImprovementFlag_spec (hz : IsPrimitiveRoot ζ p)
    (pres : IsPeriodPresentation ζ E θ A) (size : ∀ i, (A i).card = finrank E K)
    (x : WrittenLattice n δ) (U : LatData E (Fin δ)) (hx : IsEncodingOf θ x U.lat)
    (hg : g ∈ Set.Ioo 0 δ) (hj : 2 ≤ j) (e : Fin r ≃ SST ((2*j) • ω δ g))
    (y : Fin r → Fin n → ℚ) (nonzero : periodReadTableau θ e y ≠ 0)
    (pure : (calculus U hg j).Pure (periodReadTableau θ e y)) {d : ℝ}
    (degree : d ≤ 2*(calculus U hg j).L.metric.degree ((calculus U hg j).L.line (periodReadTableau θ e y)).1) :
    let T := periodMultiplicationTable p (fun a => (A a).image ZMod.val)
    ∃ W : U.lat.Saturated, (writtenImprovementFlag hg T x e y).map (periodReadTableau θ (Equiv.refl _)) =
        W.1.restrictScalars ℤ ∧ moduleRank W.1 = g ∧ d ≤ 2*((2*j : ℕ) : ℝ)*U.lat.metric.degree W.1 := by
  intro T
  let C := calculus U hg j
  let u := periodReadTableau θ e y
  let W := C.sub (Submodule.span E {u})
  have valid := valid_calculus U hg j hj
  have flag := valid.flag_of_pure u nonzero pure
  have good := periodImprovementEndpoint_spec valid nonzero (Submodule.mem_span_singleton_self u)
    (finrank_span_singleton nonzero).le pure degree
  have carrier : (writtenLatticeCarrier x).map (periodReadTableau θ (Equiv.refl (Fin δ))) =
      U.lat.carrierModule.restrictScalars ℤ := by
    apply writtenLatticeCarrier_map
    intro z
    exact hx.2.1 z
  have pivot := writtenFlagFirstColumn_nonzero (m := 2*j) hg (by omega) θ e y nonzero flag
  have returned := writtenFlagCut_map hz pres size U.lat (writtenLatticeCarrier x) carrier hg.2.le e y pivot
  change (writtenImprovementFlag hg T x e y).map (periodReadTableau θ (Equiv.refl _)) =
    (U.lat.intersection (Maps.under hg.2.le u)).restrictScalars ℤ at returned
  have under : C.under (Submodule.span E {u}) = Maps.under hg.2.le u := underLine_span hg.2.le nonzero
  rw [← under] at returned
  exact ⟨W,returned,good.2.2.1,good.2.2.2⟩

end PrimeFiltration.OneField
