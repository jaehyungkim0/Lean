import PrimeFiltration.PeriodTowerProperBody
import PrimeFiltration.PeriodTowerProperCoreCost
import QL.P01.Oracle.VegasFamily

namespace PrimeFiltration.OneField

open QL QL.P01 QL.Approx QL.Boot QL.RankTwo
open scoped ENNReal

set_option maxRecDepth 1900 in
set_option maxHeartbeats 4600000 in
theorem periodTowerProperBody_vegas {Γ : Ctx} {k : Γ.ι → ℕ} (cs : ℕ)
    {q : ∀ i, PeriodTowerQuery (k i+1)} (hq : Poly Γ fun i => (q i).1)
    (hp : PolyU Γ fun i => (q i).1.conductor)
    (space : Roomy Γ (fun i => 2*(periodTowerCanonicalInput (q i)).1)
      fun i => (periodSchedulerSetting (periodTowerProperCoreOk (q i))).D) :
    Vegas Γ (fun i => (QL.gaussian cs).add (periodTowerCorrect (k i)))
      (fun i => periodTowerProperBody (q i)) (fun i => periodTowerCorrect (k i+1) (q i)) 1 := by
  obtain ⟨power,size⟩ := periodTowerCorrect_uniform
  have H := periodTowerProperCore_bounds cs power hq hp space
  let w i := (q i).1
  let c i := periodTowerChildFieldData (w i)
  let h i := periodTowerChildFieldData_valid (q i).2.1 (periodTowerProper_degree (q i))
  let ok i := periodTowerProperCoreOk (q i)
  let Θ i := periodTowerProperCoreTheta (q i)
  let D i := periodTowerProperCoreD (q i)
  let f i := periodTowerForward (n := (c i).1) (w i).conductor (Θ i) (k i)
  let a i := (baseAns cs).add (writtenPlaneAnswers (c i).1 power)
  let a' i := (baseAns cs).add (periodTowerCorrect (k i))
  let run i := periodTowerProperCore_abides (q i) (a i)
  have hm := periodTowerPlaneData_degree_poly hq
  have hn : PolyU Γ fun i => (c i).1 := (periodTowerNextDegree_poly hm).congr fun i => by
    congr 1
    exact (periodTowerChildIndex_degree (periodTowerProper_degree (q i))).symm
  have hO := periodTowerCanonicalInput_poly hq hp
  have hd : PolyU Γ fun i => (periodTowerCanonicalInput (q i)).1 :=
    PolyU.of_bd hO.sigma_fst (hm.bd.of_le fun i =>
      (periodTowerProperCore_rank (q i)).le.trans (Nat.minFac_le (q i).2.1.degree_pos))
  have settings := periodSchedulerSetting_poly hp hn ((Poly.un_const 2).un_mul hd) (Poly.const 1) ok space
  have hΘ : Poly Γ Θ := periodSchedulerCallTheta_poly settings.2.2.2
  have pow i := periodSchedulerCallTheta_pow (ok i)
  have quality i := periodTowerProperCoreQuality_le (q i)
  have depth i := periodTowerChildFieldData_depth (q i)
  let text := periodTowerForward_feas (D := D) cs power hp.toPoly hn hΘ
    (fun i => (h i).prime) (fun i => (h i).odd) (fun i => (h i).degree_pos) (fun i => (h i).degree_dvd)
    pow quality depth size
  have sub : Feas Γ a' fun i => (periodTowerProperCore (q i)).subst (f i) :=
    H.1.subst_asked (h := f) (text.le (Ctx.Le.query_mono fun i r o => (run i).asks r o))
      (fun i r o => periodTowerForward_sure (h i).prime (h i).odd (h i).degree_pos (h i).degree_dvd
        (pow i) (quality i) (depth i) size r ((run i).asks r o))
      (fun i r o => periodTowerForward_event (h i).prime (h i).odd (h i).degree_pos (h i).degree_dvd
        (pow i) (quality i) (depth i) r ((run i).asks r o))
  have feas : Feas Γ a' fun i => periodTowerProperBody (q i) := by
    unfold periodTowerProperBody
    apply sub.bind
    apply Feas.pure
    let Δ := Γ.ext (fun i => Option (WrittenPlaneReply (w i).1))
      fun i o => ((periodTowerProperCore (q i)).subst (f i)).Out (a' i) o
    have zeros : Poly Δ fun i => (0 : Fin (w i.1).1 → ℚ) :=
      Poly.lam (PolyEnum.fin hm.weaken) (Poly.const _)
    exact Poly.option_getD Poly.var zeros.inr
  obtain ⟨E,hE,e⟩ := H.2
  exact feas.vegas (fun i => periodTowerProperBody_sure cs power (q i) size)
    ⟨E,hE,fun i => (periodTowerProperBody_events cs (q i)).trans (e i)⟩

end PrimeFiltration.OneField
