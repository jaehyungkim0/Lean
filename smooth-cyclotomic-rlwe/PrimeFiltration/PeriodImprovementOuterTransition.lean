import PrimeFiltration.PeriodImprovementOuter
import PrimeFiltration.PeriodImprovementOuterScale
import PrimeFiltration.PeriodImprovementAdvanceRelation

namespace PrimeFiltration.OneField

open QL QL.P01 QL.Shape QL.Square Matrix

variable {n r u δ g j : ℕ} {hg : g ∈ Set.Ioo 0 δ} {w : AlphaEven hg (2*j) → ℕ}
    [Part3.Apps] [Pow2Rule]

/-- The exact scale and entry denominators of every successful normalized
majorant returned by the local search. -/
theorem writtenImprovementSearch_normalized (attempts p Θ : ℕ) (cells : List (List ℕ))
    (x : WrittenLattice n δ) (e : Fin r ≃ SST ((2*j) • ω δ g)) (f : Fin u ≃ SST (j • ω δ g))
    (a₀ s degree : ℚ) (T q G : WrittenCovariance (n := n) (r := r)) (χ : Fin r → Fin n → ℚ)
    (X : WrittenImprovementState n r) (ans : AllowedAnswers (WrittenImprovementSig n))
    {c : WrittenNormalizedMajorant n r}
    (out : (writtenImprovementSearch (hg := hg) attempts p Θ cells x e f a₀ s degree T q G χ X).Out
      ans (some (.inl c))) :
    let table := periodMultiplicationTable p (readPeriodCells n cells)
    c.2.2 = s/(Θ : ℚ)^2 ∧ ∀ i j k, (c.2.1 i j k).den ≤
      3*periodNormalizeGrid p table T (writtenImprovementRawScale Θ a₀ s) := by
  classical
  intro table
  let goal : WrittenImprovementResult n r → Prop := Sum.elim
    (fun a => a.2.2 = s/(Θ : ℚ)^2 ∧ ∀ i j k, (a.2.1 i j k).den ≤
      3*periodNormalizeGrid p table T (writtenImprovementRawScale Θ a₀ s)) (fun _ => True)
  have ok := periodBoundedRankDescent_sure attempts
    (writtenImprovementAdvanceTrial (hg := hg) p Θ cells x e f a₀ s degree T q G χ)
    ans (fun _ => True) goal (fun Y _ o ho a ha => ?_) X trivial
  · exact ok _ out (.inl c) rfl
  cases a with
  | inl _ => trivial
  | inr answ =>
    cases answ with
    | inr _ => trivial
    | inl m =>
      obtain ⟨raw, rawOut, post⟩ :=
        writtenImprovementAdvanceTrial_out p Θ cells x e f a₀ s degree T q G χ Y ans
          ((Option.mem_def.mp ha) ▸ ho)
      cases raw with
      | inr cut =>
        simp only [writtenImprovementAdvance] at post
        split at post
        · cases post
        · cases h : writtenImprovementEndpointTest (hg := hg) e table T cut degree <;>
            simp [table, h] at post
      | inl raw =>
        obtain ⟨S, _, reply, _, cert⟩ := writtenImprovementTrial_out p Θ cells x e f a₀ s q G χ Y ans rawOut
        cases reply with
        | inr v =>
          simp only [writtenImprovementReply, Sum.elim_inr] at cert
          split at cert <;> cases cert
        | inl H =>
          simp only [writtenImprovementReply, Sum.elim_inl] at cert
          split at cert
          · have rEq := Sum.inl.inj (Option.some.inj cert)
            subst raw
            have eq := Sum.inl.inj (Sum.inr.inj (Option.some.inj post))
            subst m
            simp only [Sum.elim_inr, Sum.elim_inl, goal, writtenImprovementNormalize,
              writtenImprovementMajorant_scale]
            exact ⟨trivial, fun i j k => resetMetric_den_le (by unfold periodNormalizeGrid; positivity)
              _ _ _ i j k⟩
          · cases cert

set_option maxHeartbeats 850000 in
theorem writtenImprovementRound_normalized (p Θ : ℕ) (cells : List (List ℕ))
    (x : WrittenLattice n δ) (e : Fin r ≃ SST ((2*j) • ω δ g)) (f : Fin u ≃ SST (j • ω δ g))
    (part : (a : AlphaEven hg (2*j)) → Fin (w a) ≃ SST a.1.nu) (a₀ s : ℚ)
    (φ G : WrittenCovariance (n := n) (r := r))
    (pieces : WrittenTableauMajorants n w) (scales : AlphaEven hg (2*j) → ℚ)
    (ans : AllowedAnswers (WrittenImprovementSig n)) {c : WrittenNormalizedMajorant n r}
    (out : (writtenImprovementRound p Θ cells x e f part a₀ s φ G pieces scales).Out ans (some (.inl c))) :
    let table := periodMultiplicationTable p (readPeriodCells n cells)
    let T := (writtenWeylLattice table x ((2*j) • ω δ g) e).2
    c.2.2 = s/(Θ : ℚ)^2 ∧ ∀ i j k, (c.2.1 i j k).den ≤
      3*periodNormalizeGrid p table T (writtenImprovementRawScale Θ a₀ s) := by
  unfold writtenImprovementRound at out
  obtain ⟨u,_,hu⟩ := Alg.out_andThen.1 out
  unfold writtenImprovementComplete at hu
  obtain ⟨z,hz,post⟩ := Alg.out_andThen.1 hu
  have eq := Option.some.inj (Alg.out_step.1 post)
  cases z with
  | inr _ => cases eq
  | inl m =>
    have same : c = m := Sum.inl.inj eq
    subst m
    exact writtenImprovementSearch_normalized (hg := hg) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ans hz

end PrimeFiltration.OneField
