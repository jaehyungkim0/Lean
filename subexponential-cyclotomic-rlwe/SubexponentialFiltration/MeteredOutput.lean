import SubexponentialFiltration.MeteredCompile
import SubexponentialFiltration.Target

namespace SubexponentialFiltration

open QL QL.Alg QL.Common QL.Sampler QL.Tape Crypto PrimeFiltration.OneField
open scoped ENNReal

/-- The machine writes the interpreter's entire screened result word.
For a timeout the output word is explicitly filled with zeros. -/
noncomputable def meteredBits {α : Type} [Enc α] (e₀ : ℕ × ℕ) (e R W N B : ℕ)
    (F : Tape.Source) (x : α) : Alg Programs (List Bool) :=
  (meteredFiltration e₀ e R W N B F x).bind fun r =>
    .pure (r.elim (List.replicate W false) fun a => bitList a.1)

theorem brisk_meteredBits {Γ : Ctx} {α : Type} [Enc α] {x : Γ.ι → α}
    (e₀ : ℕ × ℕ) (e : ℕ) (F : Tape.Source) {R W N B : Γ.ι → ℕ}
    (data : Poly Γ x) (hR : PolyU Γ R) (width : PolyU Γ W)
    (time : PolyU Γ N) (cap : Poly Γ B) :
    Brisk Γ (fun _ => timedProgramAnswers) fun i => meteredBits e₀ e (R i) (W i) (N i) (B i) F (x i) := by
  refine .bind (brisk_meteredFiltration e₀ e F data hR width time cap) (.pure ?_)
  exact Poly.option_elim Poly.var
    (Poly.list_replicate width.weaken.weakenSub (.const false)) (poly_bitList width.weaken.weaken Poly.var.fst)

open Classical in
noncomputable def badWritten (W : ℕ) (good : BitVec W → Prop) (l : List Bool) : ℝ≥0∞ :=
  if ∀ r : BitVec W, (∀ j < W, j < l.length → r.getLsbD j = l.getD j false) → good r then 0 else 1

theorem sameWritten {W : ℕ} (r a : BitVec W) :
    (∀ j < W, j < (bitList a).length → r.getLsbD j = (bitList a).getD j false) → r = a := by
  intro eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  refine (eq i hi (by simpa using hi)).trans ?_
  rw [List.getD_eq_getElem _ _ (by simpa using hi)]
  simp [bitList, BitVec.getLsbD_eq_getElem, hi]

open Classical in
theorem badWritten_bitList {W : ℕ} (good : BitVec W → Prop) (a : BitVec W) :
    badWritten W good (bitList a) = if good a then 0 else 1 := by
  unfold badWritten
  have eq : (∀ r : BitVec W, (∀ j < W, j < (bitList a).length →
      r.getLsbD j = (bitList a).getD j false) → good r) ↔ good a := by
    refine ⟨fun h => h a fun j hj hh => ?_, fun h r eq => (sameWritten r a eq).symm ▸ h⟩
    rw [List.getD_eq_getElem _ _ hh]
    simp [bitList, BitVec.getLsbD_eq_getElem, hj]
  simp only [eq]

open Classical in
theorem badWritten_dominates {W : ℕ} {good : BitVec W → Prop}
    {r : BitVec W} {l : List Bool}
    (eq : ∀ j < W, j < l.length → r.getLsbD j = l.getD j false) :
    (if good r then (0 : ℝ≥0∞) else 1) ≤ badWritten W good l := by
  unfold badWritten
  by_cases all : ∀ r : BitVec W, (∀ j < W, j < l.length → r.getLsbD j = l.getD j false) → good r
  · rw [ite_eq_left all, ite_eq_left (all r eq)]
  · rw [ite_eq_right all]
    split <;> simp

theorem badWritten_ofHalts {P : Prog Empty Empty} {ps input} {W T : ℕ}
    {good : BitVec W → Prop} {b : ℝ≥0∞} (h : Priced P ps input ⊤ (drawn emptyLaw) 0 (fun l _ => badWritten W good l)
      (Seen.start _ 0) b) :
    ENNReal.ofReal (outputWeight P ps T input (fun r => ¬good r)) ≤ b := by
  classical
  rw [← emptyLaw_avg_ite]
  have pay := h.avg_le_add (p := 0) nofun (τ := 0) (by simp)
    (g := fun r : RunOutcome Arity.empty W => @ite ℝ≥0∞ (¬good r.out) (Classical.propDecidable _) 1 0)
    (fun r l _ eq => by
      have le := badWritten_dominates (good := good) eq
      by_cases ok : good r.out
      · simp [ok]
      · simpa [ok] using le) T
  simpa only [zero_mul,zero_add] using pay

set_option maxHeartbeats 2100000 in
theorem meteredBits_law {α : Type} [Enc α] {x : α}
    {t : Alg SamplingAndCoins PeriodFiltrationRows}
    {good : PeriodFiltrationRows → Prop} {e₀ e R W N B F D T}
    {A₀ A₁ : Prog Empty Empty} {Aux} {C n : ℕ}
    (sample : Part3.Samples F.oracle (wordCs e) x t ⊤ D B T)
    (formats : Formats e₀ e C A₀ A₁ Aux) (steps : T ≤ n)
    (cap : 2*needBound e₀ C D B ≤ R) (pos : 0 < R)
    (time : 3*((3+3*R)*n) ≤ N)
    (out : t.Sure (baseAns (2*wordCs e)) fun y => good y ∧ bitSize y < W) :
    let L := (programLaws A₀ A₁).fn 0
    let correct := fun bits : BitVec W => ∃ y, good y ∧ Says bits y
    let program := meteredBits e₀ e R W N B F x
    program.wp L 0 (badWritten W (fun b => b = 0 ∨ correct b)) ≤ 0 ∧
      program.wp L 0 (badWritten W correct) ≤ 1/3 := by
  classical
  let laws := programLaws A₀ A₁
  let host := meteredFiltration e₀ e R W N B F x
  let correct := fun bits : BitVec W => ∃ y, good y ∧ Says bits y
  have sure : host.Sure laws.ans (fun r => ∀ p ∈ r, correct p.1) :=
    (meteredFiltration_sure_short sample laws.ans).mono fun _ yes r hr => by
      obtain ⟨y,tr,write⟩ := yes r hr
      exact ⟨y,(out y tr).1,write (out y tr).2⟩
  have failure : host.prob laws (· = none) ≤ 1/3 := by
    have mean := meteredFiltration_mean (W := W) (N := N) sample formats steps cap pos
    refine (prob_le_div (c := N+1) N.succ_pos (f := Machine.spent 1 N 0) ?_).trans
      (ENNReal.div_le_of_le_mul (mean.trans ?_))
    · rintro _ _ rfl
      simp [Machine.spent]
    · rw [mul_comm (1/3 : ℝ≥0∞),mul_one_div,ENNReal.le_div_iff_mul_le (by simp) (by simp)]
      exact_mod_cast (show ((3+3*R)*n)*3 ≤ N+1 by omega)
  have zeros : List.replicate W false = bitList (0 : BitVec W) := by
    apply List.ext_getElem
    · simp
    · simp [bitList]
  unfold meteredBits
  simp only [wp_bind]
  constructor
  · refine (wp_mono (laws.good 0) (g := fun _ => 0) ?_).trans wp_zero.le
    rintro (_ | a) seen
    · rw [wp_pure]
      change badWritten W _ (List.replicate W false) ≤ _
      rw [zeros,badWritten_bitList,ite_eq_left (Or.inl rfl)]
    · rw [wp_pure]
      change badWritten W _ (bitList a.1) ≤ _
      rw [badWritten_bitList,ite_eq_left (Or.inr (sure _ seen a rfl))]
  · refine (wp_mono (laws.good 0) (g := fun r => @ite ℝ≥0∞ (r = none) (Classical.propDecidable _) 1 0) ?_).trans failure
    rintro (_ | a) seen
    · rw [wp_pure]
      change badWritten W correct (List.replicate W false) ≤ _
      rw [zeros,badWritten_bitList]
      split <;> simp
    · rw [wp_pure]
      change badWritten W correct (bitList a.1) ≤ _
      rw [badWritten_bitList,ite_eq_left (sure _ seen a rfl)]
      simp

end SubexponentialFiltration
