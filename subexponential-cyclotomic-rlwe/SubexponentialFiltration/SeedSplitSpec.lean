import SubexponentialFiltration.SeedProductData
import SubexponentialFiltration.SeedSplitForm

namespace SubexponentialFiltration

open QL QL.P01 PrimeFiltration OneField RankOne Matrix Module NumberField
open scoped ENNReal

set_option maxHeartbeats 2600000 in
theorem seedSplitRound_spec {m n tries : ℕ} [NeZero m] [SphereFacts]
    {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {m} ℚ K]
    {ζ : K} {F : IntermediateField ℚ K} [IsTotallyReal F]
    {θ : Basis (Fin (n+1)) ℚ F} {T : Fin (n+1) → Fin (n+1) → Fin (n+1) → ℚ}
    (root : IsPrimitiveRoot ζ m) (B : Basis (Fin (n+1)) ℤ (𝓞 F)) (hB : ∀ i, (B i : F) = θ i)
    (hT : IsMultiplicationTable θ T) (one : Fin (n+1) → ℚ) (hOne : θ.equivFun.symm one = 1)
    (x : WrittenLattice (n+1) 2) (U : LatData F (Fin 2)) (hx : IsEncodingOf θ x U.lat)
    (v₀ : Place F) {sigma rho : ℚ} {D : ℝ}
    (lineBound : seedScalarDegree (U.ideal 0) (U.T 0 0) ≤ D)
    (quotBound : seedScalarDegree (U.ideal 1) (θ.equivFun.symm (seedQuotientMetric T x)) ≤ D)
    (budget : ∀ {s : ℚ}, 0 < s → Real.log (s : ℝ) ≤ 4*D+1+
      2*Real.log (320*(((n+1)*m : ℕ) : ℝ)*(n+1 : ℕ)*√(periodRootLog (n+1) : ℝ)) →
        periodRootTolerance ((n+1)*m) (n+1) s ≤ rho)
    (ans : AllowedAnswers SamplingAndCoins) :
    let run := seedSplitRound m tries T one x sigma
    run.Sure ans (fun o => ∀ f ∈ o,
      let Y := f.map θ.equivFun.symm
      U.lat.HasIntegralValues Y ∧ TotLe (((sigma-2*rho : ℚ) : F) • U.T) Y ∧
        TotLe Y (((sigma+2*rho : ℚ) : F) • U.T)) ∧
    run.prob gauss (· = none) ≤ 6 * (1/2 : ℝ≥0∞)^tries := by
  intro run
  let gw := x.2 0 0
  let hw := seedQuotientMetric T x
  let tw := periodProduct T (x.2 0 1) (tableScalarInverse T gw)
  let H := sigma • x.2
  let e (i : Fin 2) : Fin (n+1) → ℚ := if i = 0 then gw else hw
  obtain ⟨mat,_,_,gp,hp⟩ := seedMetric_spec hT x U hx v₀
  have gp' (i : Fin 2) (v : Place F) : 0 < v (θ.equivFun.symm (e i)) := by
    fin_cases i
    · exact gp v
    · exact hp v
  have d (i : Fin 2) : seedScalarDegree (U.ideal i) (θ.equivFun.symm (e i)) ≤ D := by
    fin_cases i
    · have h : U.T 0 0 = θ.equivFun.symm (e 0) := congrFun₂ mat 0 0
      exact h ▸ lineBound
    · exact quotBound
  have localRound (i j : Fin 2) (center : Fin (n+1) → ℚ) :=
    splitProductRound_spec (tries := tries) root B hB hT one hOne
      (scalarProductInput x i j (e i) (e j))
      (seedProductData U i j _ _ (gp' i) (gp' j))
      (seedProductData_encoding hx i j (e i) (e j) (gp' i) (gp' j)).1 v₀ center
      (seedProductData_encoding hx i j (e i) (e j) (gp' i) (gp' j)).2
      (rho := rho) (fun hs log => budget hs (log.trans (by
        rw [seedProductData_degree]
        linarith only [d i,d j])))
  change (Alg.andThen (splitProductRound m tries T one (scalarProductInput x 0 0 (e 0) (e 0)) (H 0 0)) _).Sure ans _ ∧
    run.prob gauss (· = none) ≤ _
  constructor
  · intro o trace f mem
    have eq : o = some f := mem
    subst o
    obtain ⟨a,ta,more⟩ := Alg.out_andThen.mp trace
    obtain ⟨b,tb,more⟩ := Alg.out_andThen.mp more
    obtain ⟨c,tc,done⟩ := Alg.out_andThen.mp more
    have ff : some f = some (!![a,b;b,c] : WrittenPlaneForm (n+1)) := by simpa using done
    cases ff
    obtain ⟨aa,aaa⟩ := (localRound 0 0 _ ans).1.sure _ ta a rfl
    obtain ⟨bb,bbb⟩ := (localRound 0 1 _ ans).1.sure _ tb b rfl
    obtain ⟨cc,ccc⟩ := (localRound 1 1 _ ans).1.sure _ tc c rfl
    simp only [seedProductData] at aaa bbb ccc
    exact seedSplitForm_correct hT x U hx v₀ a b c aa bb cc aaa bbb ccc
  · have bound :
      run.prob gauss (· = none) ≤
        ((1/2 : ℝ≥0∞)^tries+(1/2 : ℝ≥0∞)^tries) +
        (((1/2 : ℝ≥0∞)^tries+(1/2 : ℝ≥0∞)^tries)+
        (((1/2 : ℝ≥0∞)^tries+(1/2 : ℝ≥0∞)^tries)+0)) := by
      refine Alg.prob_andThen ((localRound 0 0 (H 0 0) gauss.ans).2) (fun a _ => ?_)
      refine Alg.prob_andThen ((localRound 0 1 (writtenSplitCross T tw (H 0 0) (H 0 1) a) gauss.ans).2) (fun b _ => ?_)
      refine Alg.prob_andThen ((localRound 1 1 (writtenSplitLast T tw (H 0 0) (H 0 1)
        (H 1 1) a b) gauss.ans).2) (fun c _ => ?_)
      exact (Alg.prob_eq_zero (.step (by simp))).le
    convert bound using 1
    ring

end SubexponentialFiltration
