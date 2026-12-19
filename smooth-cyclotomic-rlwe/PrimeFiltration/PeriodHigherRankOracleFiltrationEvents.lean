import PrimeFiltration.PeriodHigherRankOracleFiltration
import PrimeFiltration.PeriodModificationRecodeInputCost
import PrimeFiltration.PeriodDyadicEventBudget

namespace PrimeFiltration.OneField

open QL QL.P01 QL.Shape QL.Approx QL.Boot Matrix Module NumberField
open scoped ENNReal

set_option maxHeartbeats 2800000 in
theorem periodHigherRankOracleFiltration_events_bounded {Γ : Ctx} {p n δ : Γ.ι → ℕ}
    {K : Γ.ι → Type} [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    [∀ i, Fact (p i).Prime] [∀ i, IsCyclotomicExtension {p i} ℚ (K i)]
    {ζ : ∀ i, K i} {F : ∀ i, IntermediateField ℚ (K i)} [∀ i, IsTotallyReal (F i)]
    {θ : ∀ i, Basis (Fin (n i+1)) ℚ (F i)} {A : ∀ i, Fin (n i+1) → Finset (ZMod (p i))}
    {U : ∀ i, LatData (F i) (Fin (δ i))} {x : ∀ i, WrittenLattice (n i+1) (δ i)}
    {planeScale : Γ.ι → ℚ} {laws : ∀ i, Laws (writtenPlaneSig (n i+1))} {failure : Γ.ι → ℝ}
    (hodd : ∀ i, 2 < p i) (hz : ∀ i, IsPrimitiveRoot (ζ i) (p i)) (pres : ∀ i, IsPeriodPresentation (ζ i) (F i) (θ i) (A i))
    (size : ∀ i a, (A i a).card = finrank (F i) (K i))
    (realField : ∀ i (w : F i →+* ℂ), ∃ v : F i →+* ℝ, w = Complex.ofRealHom.comp v)
    (enc : ∀ i, IsEncodingOf (θ i) (x i) (U i).lat) (v₀ : ∀ i, Place (F i))
    (ok : ∀ i, ParOk (periodCalibration (p i) (n i+1), δ i, periodExactTolerance (n i+1)))
    (space : Roomy Γ δ fun i => (periodSchedulerSetting (ok i)).D)
    (hp : PolyU Γ p) (hn : PolyU Γ n) (hδ : PolyU Γ δ) (matrixRoom : PBd Γ fun i => p i ^ (δ i * δ i))
    (hCells : Poly Γ fun i => writeCells (A i)) (hx : Poly Γ x)
    (lo : ∀ i, 1 ≤ planeScale i)
    (hi : ∀ i, planeScale i ≤ periodSchedulerCallTheta (p i) (n i+1) (δ i) (periodExactTolerance (n i+1)))
    (plane : ∀ i t, ∀ μ ∈ laws i
      (writtenImprovementPlaneQuery (periodSchedulerCallTheta (p i) (n i+1) (δ i) (periodExactTolerance (n i+1))) t),
      μ.prob {a | ¬WrittenPlaneReply.Correct (θ i) (periodSchedulerCallTheta (p i) (n i+1) (δ i) (periodExactTolerance (n i+1)))
        (periodSchedulerCallTheta_pow (ok i)) (planeScale i) t a} ≤ failure i)
    (accurate : ∀ i, failure i ≤ 1/32) :
    ∃ B, PBd Γ B ∧ ∀ i, (periodHigherRankOracleFiltration (ok i) (hodd i) (hz i) (pres i)
      (size i) (U i) (x i) (enc i) (v₀ i) (planeScale i)).events (gauss.add (laws i)) ≤ B i := by
  let η i := periodExactTolerance (n i+1)
  let lists i := periodModificationMatrices (p i) (δ i)
  let oracle i := gauss.add (laws i)
  let D := Γ.ext (fun i => Matrix (Fin (δ i)) (Fin (δ i)) (ZMod (p i))) fun i M => M ∈ lists i
  let T i := periodMultiplicationTable (p i) (fun a => (A i a).image ZMod.val)
  let R (u : D.ι) := periodModificationRecode (T u.1) (x u.1).2
    (writtenPeriodModification (fun a => (A u.1 a).card) (T u.1) (x u.1) u.2.1)
  let spec (u : D.ι) := periodModificationRecode_spec (hodd u.1) (hz u.1) (pres u.1)
    (size u.1) (U u.1) (x u.1) (enc u.1) u.2.1 (v₀ u.1)
  let V (u : D.ι) := (spec u).choose_spec.choose
  let code (u : D.ι) := (spec u).choose_spec.choose_spec.2
  let run i M := periodModificationPacketRun (ok i) (hodd i) (hz i) (pres i) (size i)
    (U i) (x i) (enc i) (v₀ i) M (planeScale i)
  have hl : Poly Γ lists := periodModificationMatrices_poly hp hδ matrixRoom
  have hn' : PolyU Γ fun i => n i+1 := hn.un_add (Poly.un_const 1)
  have hη : Poly Γ η := (Poly.const (1 : ℚ)).rat_div
    ((Poly.const (4 : ℚ)).rat_mul hn'.toPoly.rat_natCast)
  have hR : Poly D R := periodModificationRecode_from_input_poly (Γ := D)
    (fun u => hodd u.1) (fun u => hz u.1) (fun u => pres u.1) (fun u => size u.1)
    (fun u => enc u.1) hp.weaken hn'.weaken hδ.weaken hCells.weaken hx.weaken Poly.var
  obtain ⟨B,hB,localBound⟩ := periodDyadicSchedulerCycles_events_bounded (Γ := D)
    (p := fun u => p u.1) (n := fun u => n u.1) (δ := fun u => δ u.1)
    (U := V) (x := fun u => (R u).2) (scale := fun u => planeScale u.1)
    hp.weaken hn.weaken hδ.weaken hη.weaken hR.snd hCells.weaken
    (fun u => hz u.1) (fun u => pres u.1) (fun u => size u.1) (fun u => realField u.1) code
    (fun u => v₀ u.1) (fun u => ok u.1) space.weaken (fun u => lo u.1) (fun u => hi u.1)
    (fun u => plane u.1) (fun u => accurate u.1)
  obtain ⟨C,hC,uniform⟩ := hB.of_ext (Small.mem hl)
  let S i := (lists i).length * (C i + 1) + 1
  have hS : PBd Γ S := (hl.un_length.bd.mul (hC.add (.const 1))).add (.const 1)
  refine ⟨S,hS,fun i => ?_⟩
  have each M (mem : M ∈ lists i) : (run i M).events (oracle i) ≤ (C i : ℝ≥0∞) := by
    let u : D.ι := ⟨i,M,mem⟩
    have hb := localBound u
    have hl' : (B u : ℝ≥0∞) ≤ C i := Nat.cast_le.2 (uniform i M mem)
    unfold run periodModificationPacketRun
    have work := Alg.wp_bind_le (r' := 0) ((oracle i).good 1) (hb.trans hl')
      (k := fun r => (Alg.step [] ((R u).1, r.2.1.map Subtype.val) :
        Alg (WrittenImprovementSig (n i+1)) (WrittenModificationPacket (n i+1) (δ i))))
      (fun _ _ => le_rfl)
    simpa only [add_zero] using! work
  have counted : (Alg.mapA (lists i) (run i)).events (oracle i) ≤ (S i : ℝ≥0∞) := by
    simpa only [S,Nat.cast_add,Nat.cast_mul,Nat.cast_one] using!
      (Alg.wp_mapA (L := oracle i) (p := 1) (τ := 1) (T := (C i : ℝ≥0∞)) each)
  unfold periodHigherRankOracleFiltration periodModificationPacketsRun
  have work := Alg.wp_bind_le (r' := 0) ((oracle i).good 1) counted
    (k := fun packets => (Alg.step [] (writtenPeriodFiltrationRaw (T i) (x i)
      (periodModificationPacketGroups (p i) (T i) (x i) packets)) :
      Alg (WrittenImprovementSig (n i+1)) (List (List (List ℤ)))))
    (fun _ _ => le_rfl)
  simpa only [add_zero] using! work

end PrimeFiltration.OneField
