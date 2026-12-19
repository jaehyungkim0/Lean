import PrimeFiltration.PeriodWeylTidy
import PrimeFiltration.PeriodSchedulerImprovementReply

namespace PrimeFiltration.OneField

open QL QL.P01 QL.Shape QL.Approx QL.Boot Matrix Module NumberField
open scoped ENNReal

/-- Normalize a successful majorant reply. The branch with a certified
saturated subgroup keeps the original witness and coordinate group. -/
noncomputable def periodTidyImprovementReply {n δ : ℕ} {F : Type} [Field F] [NumberField F]
    (θ : Basis (Fin n) ℚ F) (U : HermitianLattice F (Fin δ)) (p : ℕ)
    (table : Fin n → Fin n → Fin n → ℚ) (x : WrittenLattice n δ) (ν : Shape δ)
    (a : WrittenImprovementOutput n (writtenShapeRank ν) δ) :
    Option (WrittenNormalizedMajorant n (writtenShapeRank ν) ⊕ WrittenSaturated θ U) :=
  (periodSchedulerImprovementReply θ U a).map (Sum.map (writtenWeylDyadicNormalize p table x ν) id)

/-- The raw descent uses a smaller oracle bound. For its local proof one
can lower only the cQ field of the setting, using the same shapes and weights. -/
private noncomputable def periodSmallerLoss {N δ : ℕ} {η : ℝ} (P : Setting Const.boot N δ η)
    (c : ℝ) (lo : 0 ≤ c) (hi : c ≤ P.cQ) : Setting Const.boot N δ η :=
  { P with cQ := c, cQ_nonneg := lo, cQ_le := hi.trans P.cQ_le }

variable {p n δ D Θ ω₀ : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ F} {A : Fin n → Finset (ZMod p)} [IsTotallyReal F]

set_option maxHeartbeats 3300000 in
theorem periodTidyImprovement_abides [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]
    {N : ℕ} {η : ℚ} (P : Setting Const.boot N δ η) (calibration : P.cQ = 22 * Real.log (Θ : ℚ))
    (large : 2*ω₀ ≤ Θ) (sizeCall : 1 ≤ ω₀)
    (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ F θ A)
    (size : ∀ i, (A i).card = finrank F K)
    (realField : ∀ w : F →+* ℂ, ∃ v : F →+* ℝ, w = Complex.ofRealHom.comp v)
    (U : LatData F (Fin δ)) (x : WrittenLattice n δ) (hx : IsEncodingOf θ x U.lat) (v₀ : Place F)
    {g j : ℕ} (hg : g ∈ Set.Ioo 0 δ)
    (init : WrittenNormalizedMajorant n (writtenShapeRank ((2*j) • ω δ g)))
    (children : (a : Pset δ g j) → WrittenNormalizedMajorant n (writtenShapeRank (nuOf g (2*j) a.1)))
    (target : ℚ) (budget : PeriodSchedulerImprovementBudget p n δ g j (writtenShapeRank ((2*j) • ω δ g)) ω₀)
    {planeScale : ℚ} (lo : 1 ≤ planeScale) (hi : planeScale ≤ ω₀) (dyadic : IsPow2 (ω₀ : ℚ))
    (laws : Laws (writtenPlaneSig n)) (failure : ℝ)
    (plane : ∀ t, ∀ μ ∈ laws (writtenImprovementPlaneQuery ω₀ t),
      μ.prob {a | ¬WrittenPlaneReply.Correct θ ω₀ dyadic planeScale t a} ≤ failure)
    (accurate : failure ≤ 1/32)
    (topDim : writtenShapeRank ((2*j) • ω δ g)*n ≤ D)
    (subDim : ∀ a : Pset δ g j, writtenShapeRank (nuOf g (2*j) a.1)*n ≤ D)
    (answers : AllowedAnswers (WrittenImprovementSig n)) :
    let X := periodComputedShapeModel P calibration hz pres size realField U x hx v₀
    let q := ⟨(g,j),init,children,target⟩
    X.DescOk q →
    let table := periodMultiplicationTable p (fun a => (A a).image ZMod.val)
    let ν := (2*j) • ω δ g
    let raw := periodSchedulerImprovementRaw hg p ω₀ (writeCells A) x planeScale target init children
    let run := raw.bind fun a => Alg.step [] (a.bind (periodTidyImprovementReply θ U.lat p table x ν))
    run.Abides answers (WrittenImprovementCalls p ω₀ D)
      (fun out => ∀ a ∈ out, X.descTidy (fun ν => PeriodSchedulerTrim p table x ν) q a) ∧
    run.prob (gauss.add laws) (· = none) ≤ 1/8 := by
  intro X q hIn table ν raw run
  have wPos : (0 : ℝ) < ω₀ := by exact_mod_cast sizeCall
  have gap : 22 * Real.log (ω₀ : ℝ) + 3 ≤ P.cQ := by
    rw [calibration, Rat.cast_natCast]
    have l : (2 : ℝ)*ω₀ ≤ Θ := by exact_mod_cast large
    have h := Real.log_le_log (mul_pos two_pos wPos) l
    rw [Real.log_mul two_ne_zero wPos.ne'] at h
    linarith only [h, Real.log_two_gt_d9]
  have sign : 0 ≤ 22 * Real.log (ω₀ : ℚ) := by
    push_cast
    exact mul_nonneg (by norm_num) (Real.log_nonneg (by exact_mod_cast sizeCall))
  let P' := periodSmallerLoss P (22 * Real.log (ω₀ : ℚ)) sign
    (by push_cast; linarith only [gap])
  have cQ : P'.cQ = 22 * Real.log (ω₀ : ℚ) := rfl
  let Y := periodComputedShapeModel P' cQ hz pres size realField U x hx v₀
  have inY : Y.DescOk ⟨(g,j),init,children,target⟩ :=
    ⟨hIn.pos,hIn.lt,hIn.four_le,hIn.le,hIn.maj,hIn.pieces,hIn.pow,hIn.hyp⟩
  have rawSpec (ans) := periodSchedulerImprovementRaw_spec P' cQ hz pres size realField U x hx v₀
    hg init children target budget lo hi dyadic laws failure plane accurate topDim subDim ans inY
  let finish := periodTidyImprovementReply θ U.lat p table x ν
  have helper (ans) (a) (out : raw.Out ans (some a)) :
      ∃ b, finish a = some b ∧ X.descTidy (fun ν => PeriodSchedulerTrim p table x ν) q b := by
    have good := (rawSpec ans).1.sure _ out a rfl
    cases a with
    | inl c =>
      obtain ⟨maj,log⟩ := good inY
      let c' := writtenWeylDyadicNormalize p table x ν c
      have norm := writtenWeylDyadicNormalize_spec hz pres size realField x U hx v₀ ν c maj
      have tidy := writtenWeylDyadicNormalize_tidy p table x ν c maj.s_pos
      refine ⟨.inl c', rfl, fun _ => ⟨norm.1, ?_⟩, fun b eq => ?_⟩
      · have lgt : Real.log (c.2.2 : ℝ) ≤
            Real.log (target : ℝ) + 22 * Real.log (ω₀ : ℝ) := by
          change Real.log (c.2.2 : ℝ) ≤ Real.log (target : ℝ) + P'.cQ at log
          simpa only [cQ,Rat.cast_natCast] using log
        change (decodeWeylMajorant θ ⟨ν,c'⟩).2.logBound ≤ Real.log (target : ℝ) + P.cQ
        have hnorm : (decodeWeylMajorant θ ⟨ν,c'⟩).2.logBound ≤ Real.log (c.2.2 : ℝ) + 3 := norm.2
        exact hnorm.trans (by linarith only [gap,lgt])
      · obtain rfl : c' = b := Sum.inl.inj eq
        exact tidy
    | inr V =>
      obtain ⟨cert,result⟩ := good
      exact ⟨.inr ⟨V,cert⟩, by
        unfold finish periodTidyImprovementReply
        rw [periodSchedulerImprovementReply_certified θ U.lat ⟨V,cert⟩]
        rfl, fun _ => result inY, fun _ e => by contradiction⟩
  refine ⟨⟨?_,(rawSpec answers).1.asks.bind fun _ _ => .step⟩,?_⟩
  · intro o out a ha
    obtain ⟨v,hv,step⟩ := Alg.out_bind.1 out
    have eq : o = v.bind finish := Alg.out_step.1 step
    cases v with
    | none => simp [eq] at ha
    | some b =>
      obtain ⟨d,hd,h⟩ := helper answers b hv
      have equal : a = d := Option.some.inj (ha.symm.trans (eq.trans hd))
      exact equal.symm ▸ h
  · change (raw.bind fun a => Alg.step [] (a.bind finish)).prob (gauss.add laws) (· = none) ≤ 1/8
    rw [Alg.prob_bind_step]
    refine (Alg.prob_mono (t := raw) (Q := (· = none)) ?_).trans (rawSpec answers).2
    intro a out h
    cases a with
    | none => rfl
    | some b =>
      obtain ⟨d,hd,_⟩ := helper (gauss.add laws).ans b out
      have bad : some d = none := hd.symm.trans h
      cases bad

end PrimeFiltration.OneField
