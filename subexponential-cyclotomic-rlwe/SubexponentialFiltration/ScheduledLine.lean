import SubexponentialFiltration.WrittenLineRecovery
import SubexponentialFiltration.ChartRetryBudget
import SubexponentialFiltration.PlanePromiseRemoval

namespace SubexponentialFiltration

open QL QL.P01 QL.RankTwo PrimeFiltration OneField NumberField Matrix Module
open scoped ENNReal

/-- Collect a polynomial packet of charts, reconstruct its primitive
component and use the exact written degree guard. -/
noncomputable def scheduledLine [Part3.Apps] [Pow2Rule] {n N₀ : ℕ}
    (N m k p : ℕ) [NeZero m] [Fact p.Prime] (D₀ : Matrix (Fin N₀) (Fin (n+1)) ℚ)
    (c : Fin (n+1) → List ℤ) (unit : Fin (n+1) → ℤ)
    (T : Fin (n+1) → Fin (n+1) → Fin (n+1) → ℚ) (one : Fin (n+1) → ℚ)
    (w : WrittenShearQuery (n+1)) : Alg SamplingAndCoins (Option (Fin (n+1) → ℚ)) :=
  let x := tableWrittenFreePlane T one w
  let depth := reconstructionDepth (writtenMinorHeight m T x)
  let trials := chartRetryCount m p depth
  (collectWrittenCharts N m k p trials depth D₀ c unit T one x).bind fun packet =>
    Alg.step [] (do
      let charts ← packet
      let rows ← recoverWrittenLineRows m p T x (intersectWrittenCharts m p depth c unit T x charts)
      checkedLineFromRows T one w x rows)

theorem scheduledLine_sound [Part3.Apps] [Pow2Rule] {n N₀ : ℕ}
    (N m k p : ℕ) [NeZero m] [Fact p.Prime] (D₀ : Matrix (Fin N₀) (Fin (n+1)) ℚ)
    (c : Fin (n+1) → List ℤ) (unit : Fin (n+1) → ℤ)
    (T : Fin (n+1) → Fin (n+1) → Fin (n+1) → ℚ) (one : Fin (n+1) → ℚ)
    (w : WrittenShearQuery (n+1)) :
    (scheduledLine N m k p D₀ c unit T one w).Sure ⊤
      (fun out => ∀ a ∈ out, tablePlaneLineAccept T one w a) := by
  intro output trace
  obtain ⟨packet,_,last⟩ := trace
  have eq := Alg.out_step.1 last
  subst output
  intro z h
  obtain ⟨charts,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨rows,_,h⟩ := Option.bind_eq_some_iff.mp h
  exact checkedLineFromRows_sound _ _ _ _ _ h

private theorem intersectWrittenCharts_le_parent {n : ℕ} (m p j : ℕ)
    (c : Fin n → List ℤ) (unit : Fin n → ℤ) (T : Fin n → Fin n → Fin n → ℚ)
    (x : WrittenLattice n 2) (charts : List ResidueLine) :
    intersectWrittenCharts m p j c unit T x charts ≤ writtenLatticeCarrier x := by
  unfold intersectWrittenCharts
  generalize writtenLatticeCarrier x = Y
  generalize (splitRootList m p).zip charts = l
  induction l generalizing Y with
  | nil => exact le_rfl
  | cons a l ih =>
    rw [List.foldl_cons]
    exact (ih _).trans inf_le_left

set_option maxHeartbeats 4800000 in
theorem scheduledLine_probability [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound] [SphereFacts]
    {N m n k p : ℕ} [NeZero m] [Fact p.Prime] (hN : 2 ≤ N) (hn : n+1 ≤ N) (hm : m ≤ 2*N^2)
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
    (v₀ : Place F) (w : WrittenShearQuery (n+1)) (valid : ValidShear w) (aspect : 1 ≤ w.1)
    (strict : (decodeShear θ w valid).kappa + Real.log 2 < planeMaximum (decodeShear θ w valid).lat) :
    (scheduledLine N m k p D₀ c unit T one w).prob gauss (· = none) ≤ 1/8 := by
  classical
  let q := decodeShear θ w valid
  let x := tableWrittenFreePlane T one w
  let j := reconstructionDepth (writtenMinorHeight m T x)
  let trials := chartRetryCount m p j
  have enc : IsEncodingOf θ x q.data.lat := decodeShear_freePlane hT B hB one hOne w valid
  have deg : q.data.lat.deg ≤ 0 := (deg_plane q.r_pos q.t).le
  have k0 : 0 ≤ q.kappa := div_nonneg (Real.log_nonneg (by exact_mod_cast valid.2.2)) (by norm_num)
  have l0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have pos : 0 < planeMaximum q.lat := by linarith only [strict,k0,l0]
  obtain ⟨W,rank,eq⟩ := planeMaximum_attains_positive q.lat deg pos
  have large : Real.log 2 ≤ q.lat.metric.degree W.1 := by linarith only [strict,eq,k0]
  have above : q.kappa < q.lat.metric.degree W.1 := by linarith only [strict,eq,l0]
  have bound := collectWrittenCharts_probability (tries := trials) (k := k) hN hn hm hp split
    root B hB D₀ cols short c hc unit hUnit hT one hOne q.data x enc v₀ deg W rank large j
  unfold scheduledLine
  rw [Alg.prob_bind_step]
  refine (Alg.prob_mono (ans := gauss.ans) ?_).trans (bound.trans (chartRetryCount_budget m p j))
  intro packet _ bad
  rintro ⟨charts,rfl,good⟩
  let Y := intersectWrittenCharts m p j c unit T x charts
  have sub : Y ≤ writtenLatticeCarrier x := intersectWrittenCharts_le_parent m p j c unit T x charts
  have pre := intersectWrittenCharts_spec hp split root B hB c hc unit hUnit hT q.data x enc W j charts good
  obtain ⟨R,exactRows,space⟩ := recoverWrittenLineRows_spec (m := m) (p := p)
    hT q.lat x enc W rank (eq ▸ pos.le) Y sub pre
  have accepts := checkedLineFromRows_complete hT one hOne B hB w valid aspect x R W rank above space
  have neq := Option.isSome_iff_ne_none.mp accepts
  have bad' : (recoverWrittenLineRows m p T x Y >>= checkedLineFromRows T one w x) = none := bad
  rw [exactRows] at bad'
  exact neq bad'

end SubexponentialFiltration
