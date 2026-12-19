import PrimeFiltration.PeriodImprovementEndpointCoefficients
import PrimeFiltration.PeriodImprovementEndpointPure

namespace PrimeFiltration.OneField

open QL QL.P01 QL.Shape QL.Square QL.Descent Matrix NumberField Module

/-- A candidate cut can finish only when its intrinsic rank is one and
the canonical written row passes the purity and degree tests. -/
noncomputable def writtenImprovementEndpointTest {n r δ g j : ℕ}
    {hg : g ∈ Set.Ioo 0 δ} (e : Fin r ≃ SST ((2*j) • ω δ g))
    (T : Fin n → Fin n → Fin n → ℚ) (G : WrittenCovariance (n := n) (r := r))
    (X : Submodule ℤ (Fin r → Fin n → ℚ)) (x : ℚ) : Option (Fin r → Fin n → ℚ) := by
  classical
  let y := writtenImprovementLineRow X
  exact if finrank ℤ X = n ∧ writtenEndpointPure (hg := hg) e T y ∧
    writtenImprovementLineDegree T G (writtenLineCoefficients T X y) y x then some y else none

variable {n r δ g j p : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {E : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ E} {A : Fin n → Finset (ZMod p)}
    [IsTotallyReal E] [Part3.Apps] [Pow2Rule]

set_option maxHeartbeats 1500000 in
/-- The exact written endpoint test is equivalent to the intrinsic
rank, purity and degree tests for the saturated cut. -/
theorem writtenImprovementEndpointTest_iff (hz : IsPrimitiveRoot ζ p)
    (pres : IsPeriodPresentation ζ E θ A) (size : ∀ i, (A i).card = finrank E K)
    (U : LatData E (Fin δ)) (hg : g ∈ Set.Ioo 0 δ) (v : Place E)
    (e : Fin r ≃ SST ((2*j) • ω δ g)) (G : WrittenCovariance (n := n) (r := r))
    (metric : (calculus U hg j).L.metric.Over (decodeTableauForm θ e G))
    (J : Submodule E (SST ((2*j) • ω δ g) → E))
    (X : Submodule ℤ (Fin r → Fin n → ℚ)) (fg : X.FG) {x : ℚ} (hx : 0 < x)
    (decode : X.map (periodReadTableau θ e) =
      ((calculus U hg j).L.intersection J).restrictScalars ℤ) :
    let C := calculus U hg j
    let T := periodMultiplicationTable p (fun a => (A a).image ZMod.val)
    let y := writtenImprovementLineRow X
    writtenImprovementEndpointTest (hg := hg) e T G X x = some y ↔
      finrank E J = 1 ∧ C.Pure (periodReadTableau θ e y) ∧
        Real.log x ≤ 2*C.L.metric.degree (C.L.intersection J) := by
  classical
  intro C T y
  let read := periodReadTableau θ e
  let Y := C.L.intersection J
  let u := read y
  have hn : 0 < n := by
    rw [← Fintype.card_fin n, ← finrank_eq_card_basis θ]
    exact finrank_pos
  have Yrank : moduleRank Y = finrank E J := C.L.rk_saturatedCut J
  have Xrank : finrank ℤ X = finrank E J*n := (periodImprovementRank_eq θ e X Y decode).trans
    (congrArg (fun z => z*n) Yrank)
  have rankTest : finrank ℤ X = n ↔ finrank E J = 1 := by
    rw [Xrank]
    exact ⟨fun h => Nat.eq_of_mul_eq_mul_right hn (h.trans (one_mul _).symm),
      fun h => h ▸ one_mul _⟩
  by_cases rk : finrank E J = 1
  · have writtenRank := rankTest.2 rk
    obtain ⟨ymem,ynz⟩ := writtenImprovementLineRow_mem X fg (by simpa only [writtenRank] using hn)
    have uNZ : u ≠ 0 := fun h => ynz (periodReadTableau_injective θ e (h.trans read.map_zero.symm))
    have uMem : u ∈ Y := by
      have h : u ∈ X.map read := ⟨y,ymem,rfl⟩
      rwa [decode] at h
    have Yfg := C.L.fg_of_le (C.L.intersection_le J)
    obtain ⟨I,Inz,Yline⟩ :=
      exists_eq_idealLine Yfg (Yrank.trans rk) (Submodule.subset_span uMem) uNZ
    have Xline : X.map read = (idealLine I u).restrictScalars ℤ := by rw [decode, Yline]
    have coef := writtenLineCoefficients_eq hz pres size e v X y uNZ I Xline
    have d := writtenImprovementLineDegree_iff hz pres size e G (writtenLineCoefficients T X y)
      (fg.map _) y uNZ I Inz coef C.L.metric metric hx
    have pure := writtenEndpointPure_iff hz pres size U hg e y
    change (if finrank ℤ X = n ∧ writtenEndpointPure (hg := hg) e T y ∧
      writtenImprovementLineDegree T G (writtenLineCoefficients T X y) y x
      then some y else none) = some y ↔ _
    simp only [writtenRank, true_and, rk, ite_eq_left_iff, reduceCtorEq, imp_false, not_not]
    exact and_congr pure (d.trans (by rw [← Yline]))
  · have h := mt rankTest.1 rk
    change (if finrank ℤ X = n ∧ writtenEndpointPure (hg := hg) e T y ∧
      writtenImprovementLineDegree T G (writtenLineCoefficients T X y) y x
      then some y else none) = some y ↔ _
    simp [h, rk]

end PrimeFiltration.OneField
