import PrimeFiltration.PeriodTowerChildReply
import PrimeFiltration.PeriodRelativePlaneRecode
import PrimeFiltration.PeriodWrittenFreePlane

namespace PrimeFiltration.OneField

open QL QL.P01 QL.RankTwo QL.Approx QL.Boot Matrix Module NumberField

variable {p n m : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K}
    {F L : IntermediateField ℚ K} [IsTotallyReal F] [IsTotallyReal L] [NeZero m]
    {α : Basis (Fin (n+1)) ℚ F} {β : Basis (Fin m) ℚ L}
    {A : Fin (n+1) → Finset (ZMod p)} {B : Fin m → Finset (ZMod p)}
    [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]

/-- The proper-step plane input is obtained by recoding the exact
restricted free query plane from the supplied nested written cells. -/
noncomputable def periodTowerProperInput (p n m : ℕ) [NeZero m]
    (low up : List (List ℕ)) (q : WrittenShearQuery m) :=
  periodRelativePlaneRecode (n := n+1) p low up
    (writtenPeriodFreePlane (periodMultiplicationTable p (readPeriodCells m up)) q)

set_option maxHeartbeats 3800000 in
/-- A proper step supplies the written child algorithm using the computed
canonical restriction. Its guarantee is an ending-run statement
conditional on the child scheduler's recursive plane oracle. -/
theorem periodTowerProperInput_reply
    (hz : IsPrimitiveRoot ζ p) (hp : 2 < p) (incl : F ≤ L)
    (hA : IsPeriodPresentation ζ F α A) (hB : IsPeriodPresentation ζ L β B)
    (sA : ∀ i, (A i).card = finrank F K) (sB : ∀ i, (B i).card = finrank L K)
    (realField : ∀ w : F →+* ℂ, ∃ v : F →+* ℝ, w = Complex.ofRealHom.comp v) (v₀ : Place F)
    (Θ : ℕ) (pol : IsPow2 (Θ : ℚ)) (t : Fin m → ℚ) :
    letI : Algebra F L := (IntermediateField.inclusion incl).toRingHom.toAlgebra
    let q := writtenImprovementPlaneRead β Θ pol t
    let out := periodTowerProperInput p n m (writeCells A) (writeCells B) (writtenImprovementPlaneQuery Θ t)
    out.1 = finrank F L ∧ ∃ (h : ParOk (periodCalibration p (n+1), 2*out.1, 1))
      (U : LatData F (Fin (2*out.1))) (enc : IsEncodingOf α out.2.2.2 U.lat),
      ∀ (_dn : out.1 ≤ periodTowerPrimeBound p) {quality : ℚ}, 1 ≤ quality →
      quality ≤ periodSchedulerCallTheta p (n+1) (2*out.1) 1 →
      ∀ (laws : Laws (writtenPlaneSig (n+1))) (failure : ℝ),
      (∀ s, ∀ μ ∈ laws (writtenImprovementPlaneQuery (periodSchedulerCallTheta p (n+1) (2*out.1) 1) s),
        μ.prob {a | ¬WrittenPlaneReply.Correct α (periodSchedulerCallTheta p (n+1) (2*out.1) 1)
          (periodSchedulerCallTheta_pow h) quality s a} ≤ failure) →
      failure ≤ 1/32 → ∀ answers : AllowedAnswers (WrittenImprovementSig (n+1)),
      (periodTowerChildReply h U out.2.2.2 enc A (fun i => (B i).image ZMod.val)
        q.x out.2.1 out.2.2.1 quality).Abides answers
        (WrittenImprovementCalls p (periodSchedulerCallTheta p (n+1) (2*out.1) 1)
          (periodSchedulerSamplingRank (n+1) (2*out.1) (periodSchedulerSetting h).D))
        (fun o => ∃ reply, o = some reply ∧
          WrittenPlaneReply.Correct β Θ pol (periodTowerQuality p (periodTowerPrimeBound p) : ℚ) t reply) := by
  intro q out
  let : Algebra F L := (IntermediateField.inclusion incl).toRingHom.toAlgebra
  let : IsScalarTower ℚ F L := IsScalarTower.of_algHom (IntermediateField.inclusion incl)
  let T := periodMultiplicationTable p (fun i => (B i).image ZMod.val)
  let x := writtenPeriodFreePlane T (writtenImprovementPlaneQuery Θ t)
  have hx := writtenPeriodFreePlane_spec hz hB sB Θ pol t
  have re := periodRelativePlaneRecode_spec hz incl hA hB sA sB x q.lat (rk_plane q.r_pos q.t) hx
  let out' := periodRelativePlaneRecode (n := n+1) p (writeCells A) (writeCells B) x
  have same : out = out' := by unfold out periodTowerProperInput out'; rw [readPeriodCells_write]
  rw [same]
  obtain ⟨b,sel,inj,U,eq,enc⟩ := re
  have dEq : out'.1 = finrank F L := (finrank_eq_card_basis b |>.trans (Fintype.card_fin _)).symm
  have d0 : 0 < out'.1 := dEq.symm ▸ finrank_pos
  have h := periodSchedulerParOk (p := p) (n := n+1) (δ := 2*out'.1) (η := 1) (by omega) (by omega)
    (by omega) (by norm_num) (by norm_num)
  refine ⟨dEq,h,U,enc,?_⟩
  intro dn quality lo hi laws failure plane accurate answers
  have overEq : x.2.map β.equivFun.symm = q.gram :=
    writtenShearGram_eq hz hB sB q.r t
  have move {G G' : Matrix (Fin 2) (Fin 2) L} (e : G = G')
      (g : q.lat.metric.Over G) (g' : q.lat.metric.Over G') :
      periodRelativeRestriction (periodRelativePlaneBasis b) q.lat G g =
        periodRelativeRestriction (periodRelativePlaneBasis b) q.lat G' g' := by
    subst G'
    rfl
  have eq' : U.lat = (periodRelativeRestriction (periodRelativePlaneBasis b) q.lat
      q.gram (plane_over q.r_pos q.t)).pull (out'.2.2.1.map α.equivFun.symm) inj := by
    rw [← move overEq hx.2.2 (plane_over q.r_pos q.t)]
    exact eq
  exact periodTowerChildReply_abides h hz hp incl hA hB sA sB realField v₀ Θ pol t
    out'.2.1 out'.2.2.2 dn out'.2.2.1 inj U enc lo hi laws failure plane accurate answers b sel eq'

end PrimeFiltration.OneField
