import PrimeFiltration.SmoothTotientTableauSketch
import QL.Text.Alg.Ask.Sampling
import QL.Run.Texts.Sampling

namespace PrimeFiltration

open QL QL.Descent Matrix Module NumberField OneField ProbabilityTheory
open scoped MatrixOrder ENNReal

private def sketchCoinMatrix (s L : ℕ) : (Fin (s*L) → Bool) ≃ (Fin s → Fin L → Bool) where
  toFun bits i j := bits (finProdFinEquiv (i,j))
  invFun bits j := bits (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2
  left_inv bits := funext fun j => congrArg bits (finProdFinEquiv.apply_symm_apply j)
  right_inv bits := funext fun i => funext fun j => by
    change bits (finProdFinEquiv.symm (finProdFinEquiv (i,j))).1
      (finProdFinEquiv.symm (finProdFinEquiv (i,j))).2 = bits i j
    rw [Equiv.symm_apply_apply]

/-- The fair-coin interface for one sketch trial. Successful output is its
exact empirical covariance. -/
noncomputable def smoothSketchCoinTrial {N n r u : ℕ} (m Z t c : ℕ) [NeZero m] (b : ℚ)
    (D : Matrix (Fin N) (Fin n) ℚ) (T : Fin n → Fin n → Fin n → ℚ)
    (P : Matrix (Fin r × Fin r) (Fin r × Fin r) (Fin n → ℚ))
    (L : Matrix (Fin u × Fin u) (Fin r) (Fin n → ℚ))
    (B U : Matrix (Fin r) (Fin r) (Fin n → ℚ)) (V : Matrix (Fin u) (Fin u) (Fin n → ℚ)) :
    Alg SamplingAndCoins (Option (Matrix (Fin r) (Fin r) (Fin n → ℚ))) := by
  classical
  let s := sketchBatchSize n (3*Z) t c
  let trial := smoothComputedSketchTrial m Z t c b D T B U
  exact (coins (s*trial.1)).bind fun bits =>
    let rows := trial.2 (sketchCoinMatrix s trial.1 bits)
    Alg.step [] (if primePowerComputedSketchAccept Z t c b T P L B U V rows
      then some (periodMeanSq T rows) else none)

theorem smoothSketchCoinTrial_out {N n r u : ℕ} (m Z t c : ℕ) [NeZero m] (b : ℚ)
    (D : Matrix (Fin N) (Fin n) ℚ) (T : Fin n → Fin n → Fin n → ℚ)
    (P : Matrix (Fin r × Fin r) (Fin r × Fin r) (Fin n → ℚ))
    (L : Matrix (Fin u × Fin u) (Fin r) (Fin n → ℚ))
    (B U : Matrix (Fin r) (Fin r) (Fin n → ℚ)) (V : Matrix (Fin u) (Fin u) (Fin n → ℚ))
    (answers : AllowedAnswers SamplingAndCoins) :
    (smoothSketchCoinTrial m Z t c b D T P L B U V).Sure answers fun opt =>
      ∀ y, opt = some y → ∃ rows, y = periodMeanSq T rows ∧
        primePowerComputedSketchAccept Z t c b T P L B U V rows := by
  classical
  intro opt out y accepted
  obtain ⟨bits, _, result⟩ := Alg.out_bind.mp out
  have h := (Alg.out_step.mp result).symm.trans accepted
  split at h
  · rename_i ok
    exact ⟨_, (Option.some.inj h).symm, ok⟩
  · contradiction

theorem smoothSketchCoinTrial_asks {N n r u D₀ : ℕ} (m Z t c : ℕ) [NeZero m] (b : ℚ)
    (D : Matrix (Fin N) (Fin n) ℚ) (T : Fin n → Fin n → Fin n → ℚ)
    (P : Matrix (Fin r × Fin r) (Fin r × Fin r) (Fin n → ℚ))
    (L : Matrix (Fin u × Fin u) (Fin r) (Fin n → ℚ))
    (B U : Matrix (Fin r) (Fin r) (Fin n → ℚ)) (V : Matrix (Fin u) (Fin u) (Fin n → ℚ))
    (answers : AllowedAnswers SamplingAndCoins) :
    (smoothSketchCoinTrial m Z t c b D T P L B U V).Asks answers (OnInstance D₀) :=
  (asks_coins trivial).bind fun _ _ => Alg.Asks.step

set_option maxHeartbeats 800000 in
theorem smoothSketchCoinTrial_reject_half {N n r u : ℕ} (m Z t c : ℕ) [NeZero m] (b : ℚ)
    (D : Matrix (Fin N) (Fin n) ℚ) (T : Fin n → Fin n → Fin n → ℚ)
    (P : Matrix (Fin r × Fin r) (Fin r × Fin r) (Fin n → ℚ))
    (L : Matrix (Fin u × Fin u) (Fin r) (Fin n → ℚ))
    (B U : Matrix (Fin r) (Fin r) (Fin n → ℚ)) (V : Matrix (Fin u) (Fin u) (Fin n → ℚ)) :
    let s := sketchBatchSize n (3*Z) t c
    let trial := smoothComputedSketchTrial m Z t c b D T B U
    (PMF.uniformOfFintype (Fin s → Fin trial.1 → Bool)).prob
      {bits | ¬ primePowerComputedSketchAccept Z t c b T P L B U V (trial.2 bits)} ≤ 1/2 →
    (smoothSketchCoinTrial m Z t c b D T P L B U V).prob gauss (· = none) ≤ 1/2 := by
  classical
  intro s trial half
  let accept (bits : Fin s → Fin trial.1 → Bool) :=
    primePowerComputedSketchAccept Z t c b T P L B U V (trial.2 bits)
  let out (bits : Fin (s*trial.1) → Bool) :=
    if accept (sketchCoinMatrix s trial.1 bits)
      then some (periodMeanSq T (trial.2 (sketchCoinMatrix s trial.1 bits))) else none
  change (coins (s*trial.1)).prob gauss (fun bits => out bits = none) ≤ _
  refine (Alg.prob_ask_le (L := gauss) (q := Sum.inr (s*trial.1)) (r := 1/2)
    (P := fun bits => out bits = none) ?_).trans_eq ?_
  · intro μ law
    change μ = PMF.uniformOfFintype (Fin (s*trial.1) → Bool) at law
    rw [law]
    have h : (PMF.uniformOfFintype (Fin (s*trial.1) → Bool)).prob
        {bits | ¬ accept (sketchCoinMatrix s trial.1 bits)} ≤ 1/2 := by
      have equ := PMF.map_uniform_equiv (sketchCoinMatrix s trial.1)
      rwa [← equ, PMF.pr_map] at half
    refine h.trans_eq' (congrArg (PMF.uniformOfFintype (Fin (s*trial.1) → Bool)).prob ?_)
    ext bits
    change (¬accept (sketchCoinMatrix s trial.1 bits)) ↔ out bits = none
    unfold out
    split_ifs <;> simp_all
  · rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat, one_div]

set_option maxHeartbeats 1300000 in
theorem smoothSketchCoinTrial_feas {Γ : Ctx} {m N n r u Z t c : Γ.ι → ℕ} [∀ i, NeZero (m i)]
    {b : Γ.ι → ℚ} {D : ∀ i, Matrix (Fin (N i)) (Fin (n i)) ℚ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {P : ∀ i, Matrix (Fin (r i) × Fin (r i)) (Fin (r i) × Fin (r i)) (Fin (n i) → ℚ)}
    {L : ∀ i, Matrix (Fin (u i) × Fin (u i)) (Fin (r i)) (Fin (n i) → ℚ)}
    {B U : ∀ i, Matrix (Fin (r i)) (Fin (r i)) (Fin (n i) → ℚ)}
    {V : ∀ i, Matrix (Fin (u i)) (Fin (u i)) (Fin (n i) → ℚ)}
    (cs : ℕ) (hm : PolyU Γ m) (hN : PolyU Γ N) (hn : PolyU Γ n)
    (hr : PolyU Γ r) (hu : PolyU Γ u) (ht : PolyU Γ t) (hc : Poly Γ c)
    (hs : PolyU Γ fun i => sketchBatchSize (n i) (3*Z i) (t i) (c i))
    (hb : Poly Γ b) (hD : Poly Γ D) (hT : Poly Γ T) (hP : Poly Γ P) (hL : Poly Γ L)
    (hB : Poly Γ B) (hU : Poly Γ U) (hV : Poly Γ V) :
    Feas Γ (fun _ => baseAns cs) fun i =>
      smoothSketchCoinTrial (m i) (Z i) (t i) (c i) (b i) (D i) (T i) (P i) (L i) (B i) (U i) (V i) := by
  classical
  let s i := sketchBatchSize (n i) (3*Z i) (t i) (c i)
  let width i := (smoothFactors (T i) (B i)).length
  have hw : PolyU Γ width := (smoothFactors_poly hn hr hT hB).un_length
  unfold smoothSketchCoinTrial
  refine (Feas.coins (cs := cs) (hs.un_mul hw)).bind (Feas.step [] ?_)
  let Δ := Γ.all fun i => Fin (s i * width i) → Bool
  have bits : Poly Δ fun i => sketchCoinMatrix (s i.1) (width i.1) i.2.1 := by
    apply Poly.lam (PolyEnum.fin hs.weaken)
    apply Poly.lam (PolyEnum.fin hw.weaken.weaken)
    let Ω := (Δ.all fun i => Fin (s i.1)).all fun q => Fin (width q.1.1)
    have a : Poly Ω fun q => q.1.2.1 := Poly.var.weaken
    have l : Poly Ω fun q => q.2.1 := Poly.var
    exact Poly.var.weaken.weaken.app (hw.toPoly.weaken.weaken.weaken.fin_prodEquiv (a.mk l))
  have rows := smoothComputedSketchTrial_poly hm.weaken hN.weaken hn.weaken hr.weaken ht.weaken hc.weaken
    hs.weaken hb.weaken hD.weaken hT.weaken hB.weaken hU.weaken bits
  have pass := primePowerComputedSketchAccept_poly hn.weaken (PolyEnum.fin hr.weaken) (PolyEnum.fin hu.weaken)
    hs.weaken hb.weaken hT.weaken hP.weaken hL.weaken hB.weaken hU.weaken hV.weaken rows
  have cov := periodMeanSq_poly (PolyEnum.fin hn.weaken) (PolyEnum.fin hr.weaken) hs.weaken hT.weaken rows
  exact Poly.ite' pass cov.some Poly.none

end PrimeFiltration
