import SubexponentialFiltration.HostedFiltrationLaw
import SubexponentialFiltration.MeteredWidth

namespace SubexponentialFiltration

open QL QL.Alg QL.Sampler QL.Tape QL.Common Crypto PrimeFiltration.OneField
open scoped ENNReal

open Classical in
private theorem outputWeight_partition {P : Prog Empty Empty} {ps input} {T W : ℕ}
    (good : BitVec W → Prop) :
    outputWeight P ps T input good + outputWeight P ps T input (¬good ·) =
      outputWeight P ps T input (fun _ : BitVec W => True) := by
  simp only [outputWeight, Prog.haltedPayoff, ← List.sum_map_add]
  exact congrArg _ (List.map_congr_left fun r _ => by by_cases good r.out <;> simp [*])

set_option maxHeartbeats 2900000 in
theorem exists_finiteFiltration {ι : Type} {sz : ι → ℕ} {input : ι → List Word}
    {α : Type} [Enc α] {x : ι → α}
    {t : ι → Alg SamplingAndCoins PeriodFiltrationRows} {good : ι → PeriodFiltrationRows → Prop}
    {e₀ : ℕ × ℕ} {e C : ℕ} {F : Tape.Source} {R W N B D T : ι → ℕ}
    {A₀ A₁ : Prog Empty Empty} {Aux}
    (formats : Formats e₀ e C A₀ A₁ Aux)
    (sample : ∀ i, Part3.Samples F.oracle (wordCs e) (x i) (t i) ⊤ (D i) (B i) (T i))
    (cap : ∀ i, 2*needBound e₀ C (D i) (B i) ≤ R i)
    (pos : ∀ i, 0 < R i) (time : ∀ i, 3*((3+3*R i)*T i) ≤ N i)
    (out : ∀ i, (t i).Sure (baseAns (2*wordCs e)) fun y => good i y ∧ bitSize y < W i)
    (hin : PBd (bare sz) fun i => (input i).length)
    (data : Poly (fed sz (fun _ => 0) input) fun p => x p.1)
    (hR : PolyU (fed sz (fun _ => 0) input) fun p => R p.1)
    (hW : PolyU (fed sz (fun _ => 0) input) fun p => W p.1)
    (hN : PolyU (fed sz (fun _ => 0) input) fun p => N p.1)
    (hB : Poly (fed sz (fun _ => 0) input) fun p => B p.1)
    (short : ∀ Cg : ℕ × ℕ, ∃ K, PBd (bare fun i => R i+B i+1) K ∧
      ∀ i, (meteredFiltration e₀ e (R i) (W i) (N i) (B i) F (x i)).Asks timedProgramAnswers
        fun q => (wordsOf (samplerDial Cg q).1).length ≤ K i) :
    ∃ (P : Prog Empty Empty) (Cg : ℕ × ℕ) (K z U : ι → ℕ),
      PBd (bare sz) z ∧ PBd (bare sz) U ∧ PBd (bare fun i => R i+B i+1) K ∧
      ∀ i, let Q := budgetTime Cg 1 1 (K i)
        let steps := P.length + ([(input i).length].map Prog.wt).sum + (z i+(z i+30*Q+1)*U i) + 1
        QubitsOn P [(input i).length] (input i) Q ∧
        HaltsOn P [(input i).length] (input i) steps ∧
        outputWeight P [(input i).length] steps (input i)
          (fun r : BitVec (W i) => r = 0 ∨ ∃ y, good i y ∧ Says r y) = 1 ∧
        (2 : ℝ)/3 ≤ outputWeight P [(input i).length] steps (input i)
          (fun r : BitVec (W i) => ∃ y, good i y ∧ Says r y) := by
  obtain ⟨t₀,run₀⟩ := exists_runner A₀
  obtain ⟨t₁,run₁⟩ := exists_runner A₁
  obtain ⟨u,coins⟩ := exists_coins
  obtain ⟨s,Cg,level,runs⟩ := samplerGuestText_machine run₀ run₁ coins
  obtain ⟨K,hK,width⟩ := short Cg
  let text i := meteredBits e₀ e (R i) (W i) (N i) (B i) F (x i)
  have asks i : (text i).Asks timedProgramAnswers fun q =>
      (wordsOf (samplerDial Cg q).1).length ≤ K i :=
    (width i).bind fun _ _ => .pure
  have compiled := brisk_meteredBits e₀ e F data hR hW hN hB
  obtain ⟨J,hJ,events⟩ := compiled.events
  obtain ⟨U,hU,dom⟩ := hJ.of_ext (small_fed hin (PBd.const 0))
  have fast i : (text i).events (.on timedProgramAnswers) ≤ U i :=
    (events ⟨i,(unpack (input i),⟨0⟩),rfl⟩).trans (Nat.cast_le.2 (dom i _ rfl))
  have code := compiled.subst (feas_samplerDispatch Cg) (fun _ q _ => samplerDispatch_sure Cg q) (by intro _ _; trivial)
  have size i q (posed : ((text i).subst (samplerDispatch Cg)).Asked samplerCallAnswers q) :
      (wordsOf q.1).length ≤ K i := by
    obtain ⟨q',asked,call⟩ := asked_subst posed
    exact samplerDispatch_asks Cg q' q call ▸ asks i q' (asked.mono fun r a => samplerDispatch_sure Cg r a)
  obtain ⟨P,z,hz,drive⟩ := exists_hostedSampler runs code.feas hin size
  refine ⟨P,Cg,K,z,U,hz,hU,hK,fun i => ?_⟩
  let Q := budgetTime Cg 1 1 (K i)
  let steps := P.length + ([(input i).length].map Prog.wt).sum + (z i+(z i+30*Q+1)*U i) + 1
  have worst := drive i Unit (worst noOracle) 1 (fun _ _ => 0) () good_worst
  simp only [mul_one,one_mul] at worst
  have timeBound := meteredHost_worst (s := s) (C := Cg) (z := z i) (fast i) (asks i)
  have halt := pricedHalts (T := z i+(z i+30*Q+1)*U i) (worst.mono (by
    rw [Nat.cast_add]
    exact add_le_add le_rfl timeBound))
  have tall := drive i ℕ (tall noOracle Q) 0 (fun _ _ => 0) 0 (level_tall (N := (Q : ℕ))).good
  simp only [mul_zero,zero_mul,zero_add,Fn.price_zero] at tall
  have tallBound := meteredHost_tall runs (asks i)
  have space := pricedQubits (tall.mono tallBound) ENNReal.zero_lt_top
  have abstract := meteredBits_law (sample i) formats le_rfl (cap i) (pos i) (time i) (out i)
  let correct := fun r : BitVec (W i) => ∃ y, good i y ∧ Says r y
  let allowed := fun r : BitVec (W i) => r = 0 ∨ correct r
  have check (P' : BitVec (W i) → Prop) (ε : ℝ≥0∞)
      (le : (text i).wp ((programLaws A₀ A₁).fn 0) 0 (badWritten (W i) P') ≤ ε) :
      ENNReal.ofReal (outputWeight P [(input i).length]
        steps (input i) (fun r => ¬P' r)) ≤ ε := by
    have valued := drive i (Seen Arity.empty) (drawn emptyLaw) 0
      (fun l _ => badWritten (W i) P' l) (Seen.start _ 0) good_drawn
    simp only [mul_zero,zero_mul,zero_add,Fn.price_zero] at valued
    exact badWritten_ofHalts (valued.mono ((meteredHost_drawn (K := K i) run₀ run₁ coins runs _).trans le))
  have sound := check allowed 0 abstract.1
  have success := check correct (1/3) abstract.2
  refine ⟨space,halt,?_,?_⟩
  · have no : outputWeight P [(input i).length] steps (input i) (fun r => ¬allowed r) = 0 :=
      ENNReal.ofReal_eq_zero.1 (le_zero_iff.1 sound) |>.antisymm (outputWeight_nonneg _)
    have one := (outputWeight_setWidth (m := 0) (N := W i) (Nat.zero_le _) (fun _ => True)).symm.trans (haltingOutputEnds halt)
    linarith [outputWeight_partition (P := P) (ps := [(input i).length]) (input := input i) (T := steps) allowed, one]
  · have fail := ENNReal.toReal_mono (by simp : (1/3 : ℝ≥0∞) ≠ ⊤) success
    rw [ENNReal.toReal_ofReal (outputWeight_nonneg _)] at fail
    norm_num [ENNReal.toReal_div] at fail
    have one := (outputWeight_setWidth (m := 0) (N := W i) (Nat.zero_le _) (fun _ => True)).symm.trans (haltingOutputEnds halt)
    linarith [outputWeight_partition (P := P) (ps := [(input i).length]) (input := input i) (T := steps) correct, one]

end SubexponentialFiltration
