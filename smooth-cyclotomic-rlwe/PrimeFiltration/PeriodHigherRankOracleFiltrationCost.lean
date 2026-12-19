import PrimeFiltration.PeriodHigherRankOracleFiltration
import PrimeFiltration.PeriodModificationPacketRunCost
import PrimeFiltration.PeriodModificationPacketGroupsCost
import QL.Run.Short.Lists

namespace PrimeFiltration.OneField

open QL QL.P01 QL.Shape QL.Approx QL.Boot Matrix Module NumberField

set_option maxHeartbeats 2800000 in
theorem periodHigherRankOracleFiltration_feas {Γ : Ctx} {p n δ : Γ.ι → ℕ}
    (cs power : ℕ) {K : Γ.ι → Type} [∀ i, Field (K i)] [∀ i, NumberField (K i)]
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
    (hCells : Poly Γ fun i => writeCells (A i)) (hx : Poly Γ x) (hScale : Poly Γ planeScale)
    (lo : ∀ i, 1 ≤ planeScale i)
    (hi : ∀ i, planeScale i ≤ periodSchedulerCallTheta (p i) (n i+1) (δ i) (periodExactTolerance (n i+1)))
    (plane : ∀ i t, ∀ μ ∈ laws i
      (writtenImprovementPlaneQuery (periodSchedulerCallTheta (p i) (n i+1) (δ i) (periodExactTolerance (n i+1))) t),
      μ.prob {a | ¬WrittenPlaneReply.Correct (θ i) (periodSchedulerCallTheta (p i) (n i+1) (δ i) (periodExactTolerance (n i+1)))
        (periodSchedulerCallTheta_pow (ok i)) (planeScale i) t a} ≤ failure i)
    (accurate : ∀ i, failure i ≤ 1/32) :
    Feas Γ (fun i => (baseAns cs).add (writtenPlaneAnswers (n i+1) power)) fun i =>
      periodHigherRankOracleFiltration (ok i) (hodd i) (hz i) (pres i) (size i) (U i) (x i) (enc i) (v₀ i) (planeScale i) := by
  let η i := periodExactTolerance (n i+1)
  let lists i := periodModificationMatrices (p i) (δ i)
  let answers i := (baseAns cs).add (writtenPlaneAnswers (n i+1) power)
  let D := Γ.ext (fun i => Matrix (Fin (δ i)) (Fin (δ i)) (ZMod (p i))) fun i M => M ∈ lists i
  have hl : Poly Γ lists := periodModificationMatrices_poly hp hδ matrixRoom
  have hn' : PolyU Γ fun i => n i+1 := hn.un_add (Poly.un_const 1)
  have hη : Poly Γ η := (Poly.const (1 : ℚ)).rat_div
    ((Poly.const (4 : ℚ)).rat_mul hn'.toPoly.rat_natCast)
  have each := periodModificationPacketRun_feas (Γ := D) (p := fun u => p u.1)
    (n := fun u => n u.1) (δ := fun u => δ u.1) (η := fun u => η u.1) (M := fun u => u.2.1)
    (planeScale := fun u => planeScale u.1) (laws := fun u => laws u.1) (failure := fun u => failure u.1)
    cs power (fun u => hodd u.1) (fun u => hz u.1) (fun u => pres u.1) (fun u => size u.1)
    (fun u => realField u.1) (fun u => enc u.1) (fun u => v₀ u.1) (fun u => ok u.1)
    space.weaken hp.weaken hn.weaken hδ.weaken hη.weaken hCells.weaken hx.weaken Poly.var hScale.weaken
    (fun u => lo u.1) (fun u => hi u.1) (fun u => plane u.1) (fun u => accurate u.1)
  let run i := periodModificationPacketsRun (ok i) (hodd i) (hz i) (pres i) (size i)
    (U i) (x i) (enc i) (v₀ i) (planeScale i)
  have batch : Feas Γ answers run := Feas.mapA hl each
  let E := Γ.ext (fun i => List (WrittenModificationPacket (n i+1) (δ i))) fun i packets =>
    (run i).Out (answers i) packets
  let T i := periodMultiplicationTable (p i) (fun a => (A i a).image ZMod.val)
  have hT : Poly Γ T := (periodMultiplicationTable_poly hp.toPoly (readPeriodCells_poly hn' hCells)).congr
    fun i => congrArg (periodMultiplicationTable (p i)) (readPeriodCells_write (A i))
  let packets (u : E.ι) := u.2.1
  have good (u : E.ι) := (periodModificationPacketsRun_abides (ok u.1) (hodd u.1) (hz u.1) (pres u.1)
    (size u.1) (realField u.1) (U u.1) (x u.1) (enc u.1) (v₀ u.1) (lo u.1) (hi u.1)
    (laws u.1) (failure u.1) (plane u.1) (accurate u.1) (answers u.1)).sure (packets u) u.2.2
  have admissible (u : E.ι) := (periodModificationPackets_spec (hodd u.1) (hz u.1) (pres u.1)
    (size u.1) (U u.1).lat (x u.1) (enc u.1) (packets u) (good u).1 (good u).2).1
  have fg (u : E.ι) (packet : WrittenModificationPacket (n u.1+1) (δ u.1))
      (mem : packet ∈ packets u) (Y) (hY : Y ∈ packet.2) : Y.FG := by
    obtain ⟨S,hB,W,e,_⟩ := (good u).1 packet mem
    obtain ⟨Z,_,rfl⟩ := List.mem_map.1 (e.symm ▸ hY)
    exact (Submodule.fg_map_iff _ (periodReadTableau_injective (θ u.1) (Equiv.refl _))).1
      ((WrittenSaturated.map_read Z).symm ▸
        (WrittenSaturated.read Z).asLattice.finitelyGenerated.restrictScalars)
  have hg := periodModificationPacketGroups_poly (Γ := E) hn'.weaken hδ.weaken hp.toPoly.weaken
    hT.weaken hx.weaken (show Poly E packets from Poly.var) fg
  have done := writtenPeriodFiltrationRaw_poly (Γ := E) (θ := fun u => θ u.1)
    (U := fun u => (U u.1).lat) hn'.weaken hδ.weaken hT.weaken hx.weaken hg admissible
  exact batch.bind (Feas.step [] done)

end PrimeFiltration.OneField
