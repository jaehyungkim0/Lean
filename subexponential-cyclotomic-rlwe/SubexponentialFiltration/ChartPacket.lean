import SubexponentialFiltration.ScheduledChart
import SubexponentialFiltration.ResidueRootList
import SubexponentialFiltration.ResidueCombine
import SubexponentialFiltration.ProjectiveResidue

namespace SubexponentialFiltration

open QL QL.P01 PrimeFiltration OneField Matrix Module NumberField
open scoped ENNReal

/-- Keep the selected chart for every ambient root. Equal kernels on
a subfield can occur more than once without affecting the intersection. -/
noncomputable def collectWrittenCharts [Part3.Apps] [Pow2Rule] {n N₀ : ℕ}
    (N m k p tries depth : ℕ) [NeZero m] (D₀ : Matrix (Fin N₀) (Fin (n+1)) ℚ)
    (c : Fin (n+1) → List ℤ) (unit : Fin (n+1) → ℤ)
    (T : Fin (n+1) → Fin (n+1) → Fin (n+1) → ℚ) (one : Fin (n+1) → ℚ)
    (x : WrittenLattice (n+1) 2) : Alg SamplingAndCoins (Option (List ResidueLine)) :=
  Alg.mapTry (splitRootList m p) fun a =>
    trackResidueLine p (scheduledChart N m k p a tries D₀ c unit T one x) depth

set_option maxHeartbeats 5000000 in
theorem collectWrittenCharts_probability [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound] [SphereFacts]
    {N n m k p tries : ℕ} [NeZero m] [Fact p.Prime]
    (hN : 2 ≤ N) (hn : n+1 ≤ N) (hm : m ≤ 2*N^2)
    (hp : ¬ p ∣ m) (split : m ∣ p-1)
    {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {m} ℚ K]
    {ζ : K} {F : IntermediateField ℚ K} [IsTotallyReal F]
    {θ : Basis (Fin (n+1)) ℚ F} {T : Fin (n+1) → Fin (n+1) → Fin (n+1) → ℚ}
    (root : IsPrimitiveRoot ζ m) (B : Basis (Fin (n+1)) ℤ (𝓞 F)) (hB : ∀ i, (B i : F) = θ i)
    (D₀ : Matrix (Fin (root.powerBasis ℚ).dim) (Fin (n+1)) ℚ)
    (cols : ∀ i, D₀.col i = (root.powerBasis ℚ).basis.equivFun ((B i : F) : K))
    (short : ∀ (v : Place F) i, |v (B i : F)| ≤ m)
    (c : Fin (n+1) → List ℤ) (hc : ∀ i,
      RingOfIntegers.mapRingHom F.val.toRingHom (B i) =
        ∑ j ∈ Finset.range (c i).length, ((c i).getD j 0 : 𝓞 K) * root.toInteger^j)
    (unit : Fin (n+1) → ℤ) (hUnit : unit = B.equivFun 1)
    (hT : IsMultiplicationTable θ T) (one : Fin (n+1) → ℚ) (hOne : θ.equivFun.symm one = 1)
    (U : LatData F (Fin 2)) (x : WrittenLattice (n+1) 2) (hx : IsEncodingOf θ x U.lat)
    (v₀ : Place F) (degree : U.lat.deg ≤ 0) (W : U.lat.Saturated)
    (rank : moduleRank W.1 = 1) (large : Real.log 2 ≤ U.lat.metric.degree W.1) (depth : ℕ) :
    let good (a : ℕ) (t : ResidueLine) := ∃ (ha : a < p) (base : IsPrimitiveRoot (a : ZMod p) m),
      let P := RingHom.ker (baseFieldResidue base root F.val.toRingHom split)
      let S := writtenChartSystem hp ha base root hT B hB F.val.toRingHom split x U hx
      ValidResidueLine p (depth+1) t ∧
      Submodule.span (𝓞 F) {chartLift S.frame t} ⊔ P^(depth+1) • U.lat.carrierModule =
        W.1 ⊔ P^(depth+1) • U.lat.carrierModule
    let run := collectWrittenCharts N m k p tries depth D₀ c unit T one x
    run.prob gauss (fun o => ¬ ∃ l ∈ o, List.Forall₂ good (splitRootList m p) l) ≤
      ((m.totient : ℝ≥0∞) * (((depth+1)*p+1 : ℕ) : ℝ≥0∞))*(1/4)^tries := by
  intro good run
  rw [mul_assoc,← splitRootList_length split]
  apply events_mapTry_good gauss _ _ good
  intro a ha
  obtain ⟨range,base⟩ := mem_splitRootList.mp ha
  obtain ⟨t,valid,le,budget⟩ := scheduledChart_tracking (tries := tries) (k := k)
    hN hn hm hp range split base root B hB D₀ cols short c hc unit hUnit hT one hOne U x hx
    v₀ degree W rank large depth
  refine (Alg.prob_mono (ans := gauss.ans) ?_).trans budget
  intro o _ bad eq
  have maximal : (RingHom.ker (baseFieldResidue base root F.val.toRingHom split)).IsMaximal :=
    residueRingHom_maximal (baseFieldResidue base root F.val.toRingHom split)
  exact bad ⟨t,eq,range,base,valid,saturatedChart_eq _ W rank depth t valid le⟩

end SubexponentialFiltration
