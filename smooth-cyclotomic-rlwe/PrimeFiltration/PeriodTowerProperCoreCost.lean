import PrimeFiltration.PeriodTowerProperCore
import PrimeFiltration.PeriodDyadicEventBudget

namespace PrimeFiltration.OneField

open QL QL.P01 QL.Approx QL.Boot QL.RankTwo Module NumberField
open scoped ENNReal

set_option maxRecDepth 1900 in
set_option maxHeartbeats 5500000 in
theorem periodTowerProperCore_bounds {Γ : Ctx} {k : Γ.ι → ℕ} (cs power : ℕ)
    {q : ∀ i, PeriodTowerQuery (k i+1)} (hq : Poly Γ fun i => (q i).1)
    (hp : PolyU Γ fun i => (q i).1.conductor)
    (space : Roomy Γ (fun i => 2*(periodTowerCanonicalInput (q i)).1)
      fun i => (periodSchedulerSetting (periodTowerProperCoreOk (q i))).D) :
    (Feas Γ (fun i => (baseAns cs).add (writtenPlaneAnswers
      (periodTowerChildFieldData (q i).1).1 power)) fun i => periodTowerProperCore (q i)) ∧
    ∃ E, PBd Γ E ∧ ∀ i,
      (periodTowerProperCore (q i)).events (gauss.add (periodTowerProperCoreLaw (q i))) ≤ E i := by
  let w i := (q i).1
  let h i := (q i).2.1
  let c i := periodTowerChildFieldData (w i)
  let v i := periodTowerChildFieldData_valid (h i) (periodTowerProper_degree (q i))
  let p i := (w i).conductor
  let m i := (w i).1
  let n i := periodTowerChildIndex (m i)
  let K i := CyclotomicField (p i) ℚ
  let ok i := periodTowerProperCoreOk (q i)
  let O i := periodTowerCanonicalInput (q i)
  let d i := (O i).1
  let U i := periodTowerProperCoreLat (q i)
  let enc i := periodTowerProperCoreEnc (q i)
  let scale (i : Γ.ι) : ℚ := periodTowerProperCoreQuality (q i)
  let law i := periodTowerProperCoreLaw (q i)
  let : ∀ i, Fact (p i).Prime := fun i => periodTowerDataPrime (h i)
  let : ∀ i, IsTotallyReal ((c i).field (v i)) := fun i => periodTowerDataReal (v i)
  let : ∀ i, IsTotallyReal ((w i).field (h i)) := fun i => periodTowerDataReal (h i)
  let vz (i : Γ.ι) : Place ((c i).field (v i)) := Classical.choice inferInstance
  have hm : PolyU Γ m := periodTowerPlaneData_degree_poly hq
  have hn : PolyU Γ n := (periodTowerNextDegree_poly hm).un_sub (Poly.un_const 1)
  have hO : Poly Γ O := periodTowerCanonicalInput_poly hq hp
  have hd : PolyU Γ d := PolyU.of_bd hO.sigma_fst (hm.bd.of_le fun i =>
    (periodTowerProperCore_rank (q i)).le.trans (Nat.minFac_le (h i).degree_pos))
  have hCells := (periodTowerCells_poly hp (hn.un_add (Poly.un_const 1))).congr
    fun i => (periodTowerData_cells (v i)).symm
  have hUpper := (periodTowerCells_poly hp hm).congr fun i => (periodTowerData_cells (h i)).symm
  have hUp := (readPeriodCells_poly hm hUpper).congr fun i => readPeriodCells_write ((w i).cells (h i))
  have hX := (periodTowerPlaneData_query_poly hq).snd.snd
  have hScale : Poly Γ scale := (periodTowerQuality_poly hp.toPoly (periodTowerPrimeBound_poly hp)).rat_natCast
  have lo (i : Γ.ι) : 1 ≤ scale i := by
    change (1:ℚ) ≤ (periodTowerProperCoreQuality (q i) : ℚ)
    exact_mod_cast periodTowerProperCoreQuality_pos (q i)
  have hi (i : Γ.ι) : scale i ≤ periodSchedulerCallTheta (p i) (n i+1) (2*d i) 1 := by
    change (periodTowerProperCoreQuality (q i) : ℚ) ≤ (periodTowerProperCoreTheta (q i) : ℚ)
    exact_mod_cast periodTowerProperCoreQuality_le (q i)
  have plane (i : Γ.ι) (s : Fin (n i+1) → ℚ) :
      ∀ μ ∈ law i (writtenImprovementPlaneQuery (periodSchedulerCallTheta (p i) (n i+1) (2*d i) 1) s),
      μ.prob {a | ¬ WrittenPlaneReply.Correct ((c i).basis (v i))
        (periodSchedulerCallTheta (p i) (n i+1) (2*d i) 1)
        (periodSchedulerCallTheta_pow (ok i)) (scale i) s a} ≤ 0 :=
    fun μ mem => periodTowerPlaneAllowed_failure (c i) (v i) _ _ s μ mem
  let ζ i := IsCyclotomicExtension.zeta (p i) ℚ (K i)
  let F i := (c i).field (v i)
  let α i := (c i).basis (v i)
  let A i := (c i).cells (v i)
  let real (i : Γ.ι) := periodTowerDataReal (v i)
  let prime (i : Γ.ι) := periodTowerDataPrime (h i)
  let cycl (i : Γ.ι) := periodCyclotomicField_rat (p i)
  let field (i : Γ.ι) : Field (K i) := inferInstance
  let number (i : Γ.ι) := CyclotomicField.instNumberField (p i) ℚ
  have hz (i : Γ.ι) : IsPrimitiveRoot (ζ i) (p i) := IsCyclotomicExtension.zeta_spec (p i) ℚ (K i)
  refine ⟨?_,?_⟩
  · exact @periodTowerChildReply_feas Γ p n m d cs power K field number prime cycl ζ F real α A
      U (fun i => (O i).2.2.2) scale (fun i => (w i).query.2.2)
      (fun i j => ((w i).cells (h i) j).image ZMod.val)
      (fun i => (O i).2.1) (fun i => (O i).2.2.1) law (fun _ => 0)
      hz (fun i => periodTowerData_presentation (v i)) (fun i => periodTowerData_size (v i))
      (fun i u => @periodTowerRealEmbeddings _ _ (real i) u) enc vz ok space hp hn hm hd hCells hO.sigma_snd.snd.snd
      hScale hUp hX hO.sigma_snd.fst hO.sigma_snd.snd.fst lo hi plane (fun _ => by norm_num)
  · obtain ⟨E,hE,ee⟩ := @periodDyadicSchedulerCycles_events_bounded Γ p n (fun i => 2*d i)
      (fun _ => 1) scale prime K field number cycl ζ F real α A U (fun i => (O i).2.2.2) law (fun _ => 0)
      hp hn ((Poly.un_const 2).un_mul hd) (Poly.const (1 : ℚ)) hO.sigma_snd.snd.snd hCells hz
      (fun i => periodTowerData_presentation (v i)) (fun i => periodTowerData_size (v i))
      (fun i u => @periodTowerRealEmbeddings _ _ (real i) u) enc vz ok space lo hi plane (fun _ => by norm_num)
    refine ⟨E,hE,fun i => ?_⟩
    exact ee i

end PrimeFiltration.OneField
