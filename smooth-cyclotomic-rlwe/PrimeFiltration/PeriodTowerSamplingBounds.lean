import PrimeFiltration.PeriodTowerRun
import PrimeFiltration.PeriodTowerResetRoom

namespace PrimeFiltration.OneField

open QL QL.RankTwo QL.Approx

theorem periodTowerCanonicalBase_asks (q : PeriodTowerQuery 0) (ans : AllowedAnswers SamplingAndCoins) :
    (periodTowerCanonicalBase q).Asks ans (fun _ => False) := by
  unfold periodTowerCanonicalBase periodTowerBase gaussReduce
  refine (Alg.Asks.loop_forall fun b => ?_).bind fun _ _ => Alg.Asks.pure
  unfold gaussRound
  exact Alg.Asks.step.bind fun _ _ => Alg.Asks.pure

theorem periodTowerProperCoreD_le {k : ℕ} (q : PeriodTowerQuery (k+1)) :
    periodTowerProperCoreD q ≤ periodTowerProperRoom q ^ 2 := by
  let c := periodTowerChildFieldData q.1
  let h := periodTowerChildFieldData_valid q.2.1 (periodTowerProper_degree q)
  let δ := 2*(periodTowerCanonicalInput q).1
  let D := (periodSchedulerSetting (periodTowerProperCoreOk q)).D
  have nle : c.1 ≤ periodTowerProperRoom q :=
    (periodTowerData_degree_le h).trans (le_max_left _ _)
  have V : (1+2*D)^(δ*(δ-1)/2) ≤ periodTowerProperRoom q := by
    have exponent : δ * (δ-1) / 2 ≤ δ^2 :=
      (Nat.div_le_self ..).trans (by rw [pow_two]; exact Nat.mul_le_mul_left _ (Nat.sub_le ..))
    have bound : (1+2*D)^(δ*(δ-1)/2) ≤ room δ (2*D) := by
      unfold room
      exact (Nat.pow_le_pow_right (by positivity) exponent).trans (Nat.pow_le_pow_left (by omega) _)
    exact bound.trans (le_max_right _ _)
  unfold periodTowerProperCoreD periodSchedulerSamplingRank
  rw [pow_two]
  exact Nat.mul_le_mul nle V

theorem periodTowerProperQueryLength_bounded (cs : ℕ) :
    ∃ K, PBd PeriodTowerProperCtx K ∧ ∀ (i : PeriodTowerProperCtx.ι),
      (periodTowerProperBody i.2).Asks ((QL.gaussian cs).add (periodTowerCorrect i.1)).ans
        (Sum.elim (fun q => (InterfaceCode.q (S := SamplingAndCoins) q).size ≤ K i) ⊤) := by
  have hq : Poly PeriodTowerProperCtx fun i => (i.2.1 : PeriodTowerPlaneData) := ⟨.inp,PBd.two_of_two⟩
  have V := periodTowerProperBody_vegas (Γ := PeriodTowerProperCtx) cs hq periodTowerProperCtx_conductor
    periodTowerProperCtx_room
  obtain ⟨R,Y,Q,O,Z,hY,hQ,hO,hZ,run⟩ := V.runs
  refine ⟨Q,hQ,fun i => (run i).asks.mono ?_⟩
  intro r b
  cases r with
  | inl r => exact (Nat.le_add_left ..).trans b
  | inr r => trivial

/-- When all lower-stage input strings reset to the common cap, all
actual sampler calls stay within the same dimension and length envelopes. -/
theorem periodTowerRun_sampling {cs p H e : ℕ}
    (own : ∀ k (q : PeriodTowerQuery (k+1)), q.1.conductor = p →
      (periodTowerProperBody q).Asks ((QL.gaussian cs).add (periodTowerCorrect k)).ans
        (Sum.elim (fun r => OnInstance H r ∧
          (InterfaceCode.q (S := SamplingAndCoins) r).size ≤ H*(1+leafCount q.1)^e)
          (fun r : PeriodTowerQuery k => r.1.conductor = p ∧ 1+leafCount r.1 ≤ H))) :
    ∀ k (q : PeriodTowerQuery k), q.1.conductor = p → ∀ B, 1+leafCount q.1 ≤ B → H ≤ B →
      (periodTowerRun k q).Asks (baseAns cs)
        (fun r => OnInstance H r ∧ (InterfaceCode.q (S := SamplingAndCoins) r).size ≤ H*B^e) := by
  intro k
  induction k with
  | zero => intro q _ _ _ _; exact (periodTowerCanonicalBase_asks q (baseAns cs)).mono fun _ => False.elim
  | succ k ih =>
    intro q eq B short hB
    have calls := own k q eq
    exact Alg.Asks.answer_asked
      (t := periodTowerProperBody q) (h := periodTowerRun k)
      (fun r _ => periodTowerRun_sure cs k r)
      (fun r o => let allowed := calls (.inl r) o
        ⟨allowed.1,allowed.2.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left short _))⟩)
      (fun r o => let allowed := calls (.inr r) o
        ih r allowed.1 B (allowed.2.trans hB) hB)

end PrimeFiltration.OneField
