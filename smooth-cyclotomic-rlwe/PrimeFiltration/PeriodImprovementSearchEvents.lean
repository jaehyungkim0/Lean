import PrimeFiltration.PeriodImprovementAdvanceRelation
import PrimeFiltration.PeriodBoundedRankEvents

namespace PrimeFiltration.OneField

open QL QL.P01 QL.Shape QL.Square Matrix Module
open scoped ENNReal

theorem events_andThen_le {S : Interface} {α β : Type} {L : Laws S}
    {t : Alg S (Option α)} {k : α → Alg S (Option β)} {a b : ℝ≥0∞}
    (first : t.events L ≤ a) (next : ∀ x, t.Out L.ans (some x) → (k x).events L ≤ b) :
    (t.andThen k).events L ≤ a+b := by
  apply Alg.wp_bind_le (L.good 1) first
  rintro (_ | x) h
  · exact zero_le
  · exact next x h

variable {n r u δ g j : ℕ} [Part3.Apps] [Pow2Rule]
  {hg : g ∈ Set.Ioo 0 δ}
  (p Θ : ℕ) (cells : List (List ℕ)) (x : WrittenLattice n δ)
  (e : Fin r ≃ SST ((2*j) • ω δ g)) (f : Fin u ≃ SST (j • ω δ g))
  (a₀ s degree : ℚ) (T q G : WrittenCovariance (n := n) (r := r)) (χ : Fin r → Fin n → ℚ)
  (X : WrittenImprovementState n r) (laws : Laws (writtenPlaneSig n))

omit hg a₀ degree T X in
theorem writtenImprovementDraw_events :
    (writtenImprovementDraw p Θ cells x e f s q G χ).events gauss ≤ 1 := by
  unfold Alg.events writtenImprovementDraw
  let query := writtenImprovementQuery p cells x e q G χ
  have cost : (sample query).events gauss ≤ 1 := Alg.events_ask gauss (.inl query)
  refine le_trans (Alg.wp_bind_le (r' := 0) (gauss.good 1) cost (fun _ _ => le_rfl)) ?_
  simp

omit hg degree T in
theorem writtenImprovementTrial_events :
    (writtenImprovementTrial p Θ cells x e f a₀ s q G χ X).events (gauss.add laws) ≤ 2 := by
  let L := gauss.add laws
  have cost : ((writtenImprovementDraw p Θ cells x e f s q G χ).inl).events L ≤ 1 := by
    unfold Alg.events
    rw [Alg.wp_inl]
    exact writtenImprovementDraw_events p Θ cells x e f s q G χ
  unfold writtenImprovementTrial
  refine (events_andThen_le cost (b := 1) ?_).trans (by norm_num)
  intro y _
  let w := writtenImprovementPlaneQuery Θ y.2.2
  have ask : (Alg.ask (S := WrittenImprovementSig n) (.inr w)).events L ≤ 1 := Alg.events_ask L (.inr w)
  have bound := Alg.wp_bind_le (r' := 0) (L.good 1) ask
    (k := fun ans => Alg.step [] (writtenImprovementReply p Θ cells a₀ s q G χ X y ans))
    (fun _ _ => le_rfl)
  rw [add_zero] at bound
  exact bound

theorem writtenImprovementAdvanceTrial_events :
    (writtenImprovementAdvanceTrial (hg := hg) p Θ cells x e f a₀ s degree T q G χ X).events
      (gauss.add laws) ≤ 2 := by
  unfold writtenImprovementAdvanceTrial
  refine (events_andThen_le (writtenImprovementTrial_events p Θ cells x e f a₀ s q G χ X laws)
    (b := 0) (fun _ _ => le_rfl)).trans_eq (add_zero _)

theorem writtenImprovementSearch_events (attempts : ℕ) :
    (writtenImprovementSearch (hg := hg) attempts p Θ cells x e f a₀ s degree T q G χ X).events
      (gauss.add laws) ≤ (finrank ℤ X + 1) * (1 + (attempts * 3 + 1)) := by
  classical
  let L := gauss.add laws
  let step := writtenImprovementAdvanceTrial (hg := hg) p Θ cells x e f a₀ s degree T q G χ
  have less (Y Z : WrittenImprovementState n r) (_ : True)
      (out : (step Y).Out L.ans (some (.inl Z))) : True ∧ finrank ℤ Z < finrank ℤ Y := by
    obtain ⟨a,_,eq⟩ := writtenImprovementAdvanceTrial_out p Θ cells x e f a₀ s degree T q G χ Y L.ans out
    refine ⟨trivial,?_⟩
    cases a with
    | inl c => simp [writtenImprovementAdvance] at eq
    | inr Y' =>
      rw [writtenImprovementAdvance] at eq
      split at eq
      · rename_i strict
        have : Y' = Z := Sum.inl.inj (Option.some.inj eq)
        exact this ▸ strict.2
      · cases result : writtenImprovementEndpointTest (hg := hg) e
            (periodMultiplicationTable p (readPeriodCells n cells)) T Y' degree <;> simp [result] at eq
  have main := periodBoundedRankDescent_events attempts step L (fun _ => True) (fun Y => finrank ℤ Y) X trivial
    less (fun Y _ => writtenImprovementAdvanceTrial_events p Θ cells x e f a₀ s degree T q G χ Y laws)
  simpa only [show (2 : ℝ≥0∞) + 1 = 3 by norm_num] using! main

end PrimeFiltration.OneField
