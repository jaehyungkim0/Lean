import PrimeFiltration.SmoothTotientImprovementAdvance
import PrimeFiltration.PeriodImprovementSearchEvents
import PrimeFiltration.PeriodBoundedRankEvents

namespace PrimeFiltration

open QL QL.P01 QL.Shape QL.Square Matrix Module OneField
open scoped ENNReal

variable {n r u δ g j : ℕ} [Part3.Apps] [Pow2Rule]
  {hg : g ∈ Set.Ioo 0 δ}
  (p Θ : ℕ) (table : Fin n → Fin n → Fin n → ℚ) (one : Fin n → ℚ) (x : WrittenLattice n δ)
  (e : Fin r ≃ SST ((2*j) • ω δ g)) (f : Fin u ≃ SST (j • ω δ g))
  (a₀ s degree : ℚ) (T q G : WrittenCovariance (n := n) (r := r)) (χ : Fin r → Fin n → ℚ)
  (X : WrittenImprovementState n r) (laws : Laws (writtenPlaneSig n))

omit hg a₀ degree T X in
theorem smoothImprovementDraw_events :
    (smoothImprovementDraw p Θ table one x e f s q G χ).events gauss ≤ 1 := by
  unfold Alg.events smoothImprovementDraw
  let query := smoothImprovementQuery p table one x e q G χ
  have cost : (sample query).events gauss ≤ 1 := Alg.events_ask gauss (.inl query)
  refine le_trans (Alg.wp_bind_le (r' := 0) (gauss.good 1) cost (fun _ _ => le_rfl)) ?_
  simp

omit hg degree T in
theorem smoothImprovementTrial_events :
    (smoothImprovementTrial p Θ table one x e f a₀ s q G χ X).events (gauss.add laws) ≤ 2 := by
  let L := gauss.add laws
  have cost : ((smoothImprovementDraw p Θ table one x e f s q G χ).inl).events L ≤ 1 := by
    unfold Alg.events
    rw [Alg.wp_inl]
    exact smoothImprovementDraw_events p Θ table one x e f s q G χ
  unfold smoothImprovementTrial
  refine (events_andThen_le cost (b := 1) ?_).trans (by norm_num)
  intro y _
  let w := writtenImprovementPlaneQuery Θ y.2.2
  have ask : (Alg.ask (S := WrittenImprovementSig n) (.inr w)).events L ≤ 1 := Alg.events_ask L (.inr w)
  have bound := Alg.wp_bind_le (r' := 0) (L.good 1) ask
    (k := fun ans => Alg.step [] (tableWrittenImprovementReply table one Θ a₀ s q G χ X y ans))
    (fun _ _ => le_rfl)
  rw [add_zero] at bound
  exact bound

theorem smoothImprovementAdvanceTrial_events :
    (smoothImprovementAdvanceTrial (hg := hg) p Θ table one x e f a₀ s degree T q G χ X).events
      (gauss.add laws) ≤ 2 := by
  unfold smoothImprovementAdvanceTrial
  refine (events_andThen_le (smoothImprovementTrial_events p Θ table one x e f a₀ s q G χ X laws)
    (b := 0) (fun _ _ => le_rfl)).trans_eq (add_zero _)

theorem smoothImprovementSearch_events (attempts : ℕ) :
    (smoothImprovementSearch (hg := hg) attempts p Θ table one x e f a₀ s degree T q G χ X).events
      (gauss.add laws) ≤ (finrank ℤ X + 1) * (1 + (attempts * 3 + 1)) := by
  classical
  let L := gauss.add laws
  let step := smoothImprovementAdvanceTrial (hg := hg) p Θ table one x e f a₀ s degree T q G χ
  have less (Y Z : WrittenImprovementState n r) (_ : True)
      (out : (step Y).Out L.ans (some (.inl Z))) : True ∧ finrank ℤ Z < finrank ℤ Y := by
    obtain ⟨a,_,eq⟩ := smoothImprovementAdvanceTrial_out p Θ table one x e f a₀ s degree T q G χ Y L.ans out
    refine ⟨trivial,?_⟩
    cases a with
    | inl c => simp [smoothImprovementAdvance] at eq
    | inr Y' =>
      rw [smoothImprovementAdvance] at eq
      split at eq
      · rename_i strict
        have : Y' = Z := Sum.inl.inj (Option.some.inj eq)
        exact this ▸ strict.2
      · cases result : tableImprovementEndpointTest (hg := hg) e
            table T Y' degree <;> simp [result] at eq
  have main := periodBoundedRankDescent_events attempts step L (fun _ => True) (fun Y => finrank ℤ Y) X trivial
    less (fun Y _ => smoothImprovementAdvanceTrial_events p Θ table one x e f a₀ s degree T q G χ Y laws)
  simpa only [show (2 : ℝ≥0∞) + 1 = 3 by norm_num] using! main

end PrimeFiltration
