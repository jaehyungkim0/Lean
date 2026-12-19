import PrimeFiltration.PeriodModificationPacketRun
import PrimeFiltration.PeriodModificationRecodeInputCost
import PrimeFiltration.PeriodDyadicSchedulerCyclesFeas

namespace PrimeFiltration.OneField

open QL QL.P01 QL.Shape QL.Approx QL.Boot Matrix Module NumberField

set_option maxHeartbeats 2200000 in
theorem periodModificationPacketRun_feas {Γ : Ctx} {p n δ : Γ.ι → ℕ} {η : Γ.ι → ℚ}
    (cs power : ℕ) {K : Γ.ι → Type} [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    [∀ i, Fact (p i).Prime] [∀ i, IsCyclotomicExtension {p i} ℚ (K i)]
    {ζ : ∀ i, K i} {F : ∀ i, IntermediateField ℚ (K i)} [∀ i, IsTotallyReal (F i)]
    {θ : ∀ i, Basis (Fin (n i+1)) ℚ (F i)} {A : ∀ i, Fin (n i+1) → Finset (ZMod (p i))}
    {U : ∀ i, LatData (F i) (Fin (δ i))} {x : ∀ i, WrittenLattice (n i+1) (δ i)}
    {planeScale : Γ.ι → ℚ} {laws : ∀ i, Laws (writtenPlaneSig (n i+1))} {failure : Γ.ι → ℝ}
    {M : ∀ i, Matrix (Fin (δ i)) (Fin (δ i)) (ZMod (p i))}
    (hodd : ∀ i, 2 < p i) (hz : ∀ i, IsPrimitiveRoot (ζ i) (p i)) (pres : ∀ i, IsPeriodPresentation (ζ i) (F i) (θ i) (A i))
    (size : ∀ i a, (A i a).card = finrank (F i) (K i))
    (realField : ∀ i (w : F i →+* ℂ), ∃ v : F i →+* ℝ, w = Complex.ofRealHom.comp v)
    (enc : ∀ i, IsEncodingOf (θ i) (x i) (U i).lat) (v₀ : ∀ i, Place (F i))
    (ok : ∀ i, ParOk (periodCalibration (p i) (n i+1), δ i, η i))
    (space : Roomy Γ δ fun i => (periodSchedulerSetting (ok i)).D)
    (hp : PolyU Γ p) (hn : PolyU Γ n) (hδ : PolyU Γ δ) (hη : Poly Γ η)
    (hCells : Poly Γ fun i => writeCells (A i)) (hx : Poly Γ x) (hM : Poly Γ M) (hScale : Poly Γ planeScale)
    (lo : ∀ i, 1 ≤ planeScale i)
    (hi : ∀ i, planeScale i ≤ periodSchedulerCallTheta (p i) (n i+1) (δ i) (η i))
    (plane : ∀ i t, ∀ μ ∈ laws i
      (writtenImprovementPlaneQuery (periodSchedulerCallTheta (p i) (n i+1) (δ i) (η i)) t),
      μ.prob {a | ¬WrittenPlaneReply.Correct (θ i) (periodSchedulerCallTheta (p i) (n i+1) (δ i) (η i))
        (periodSchedulerCallTheta_pow (ok i)) (planeScale i) t a} ≤ failure i)
    (accurate : ∀ i, failure i ≤ 1/32) :
    Feas Γ (fun i => (baseAns cs).add (writtenPlaneAnswers (n i+1) power)) fun i =>
      periodModificationPacketRun (ok i) (hodd i) (hz i) (pres i) (size i) (U i) (x i) (enc i) (v₀ i) (M i) (planeScale i) := by
  let T i := periodMultiplicationTable (p i) (fun a => (A i a).image ZMod.val)
  let R i := periodModificationRecode (T i) (x i).2
    (writtenPeriodModification (fun a => (A i a).card) (T i) (x i) (M i))
  let spec i := periodModificationRecode_spec (hodd i) (hz i) (pres i) (size i) (U i) (x i) (enc i) (M i) (v₀ i)
  let V i := (spec i).choose_spec.choose
  let code i := (spec i).choose_spec.choose_spec.2
  have hn' : PolyU Γ fun i => n i + 1 := hn.un_add (Poly.un_const 1)
  have hR : Poly Γ R := periodModificationRecode_from_input_poly hodd hz pres size enc hp hn' hδ hCells hx hM
  have base := periodDyadicSchedulerCycles_feas (Γ := Γ) (p := p) (n := n) (δ := δ) (η := η)
    (U := V) (x := fun i => (R i).2) (planeScale := planeScale) (laws := laws) (failure := failure)
    cs power hz pres size realField code v₀ ok space hp hn hδ hη hCells hR.snd hScale lo hi plane accurate
  apply base.bind
  exact Feas.step [] (hR.weaken.fst.mk (Poly.var.snd.fst.list_map Poly.var.val))

end PrimeFiltration.OneField
