import PrimeFiltration.SmoothTotientImprovementRound
import PrimeFiltration.PeriodImprovementOuterScale
import PrimeFiltration.SmoothTotientImprovementAdvance

namespace PrimeFiltration

open QL QL.P01 QL.Shape QL.Square Matrix OneField

variable {n r u δ g j : ℕ} {hg : g ∈ Set.Ioo 0 δ} {w : AlphaEven hg (2*j) → ℕ}
    [Part3.Apps] [Pow2Rule]

/-- The exact scale and entry denominators of every successful normalized
majorant returned by the local search. -/
theorem smoothImprovementSearch_normalized (attempts p Θ : ℕ) (table : Fin n → Fin n → Fin n → ℚ)
    (one : Fin n → ℚ) (x : WrittenLattice n δ) (e : Fin r ≃ SST ((2*j) • ω δ g)) (f : Fin u ≃ SST (j • ω δ g))
    (a₀ s degree : ℚ) (T q G : WrittenCovariance (n := n) (r := r)) (χ : Fin r → Fin n → ℚ)
    (X : WrittenImprovementState n r) (ans : AllowedAnswers (WrittenImprovementSig n))
    {c : WrittenNormalizedMajorant n r}
    (out : (smoothImprovementSearch (hg := hg) attempts p Θ table one x e f a₀ s degree T q G χ X).Out
      ans (some (.inl c))) :
    c.2.2 = s/(Θ : ℚ)^2 ∧ ∀ i j k, (c.2.1 i j k).den ≤
      3*tableNormalizeGrid (n*p) table T (writtenImprovementRawScale Θ a₀ s) := by
  classical
  let goal : WrittenImprovementResult n r → Prop := Sum.elim
    (fun a => a.2.2 = s/(Θ : ℚ)^2 ∧ ∀ i j k, (a.2.1 i j k).den ≤
      3*tableNormalizeGrid (n*p) table T (writtenImprovementRawScale Θ a₀ s)) (fun _ => True)
  have ok := periodBoundedRankDescent_sure attempts
    (smoothImprovementAdvanceTrial (hg := hg) p Θ table one x e f a₀ s degree T q G χ)
    ans (fun _ => True) goal (fun Y _ o ho a ha => ?_) X trivial
  · exact ok _ out (.inl c) rfl
  cases a with
  | inl _ => trivial
  | inr answ =>
    cases answ with
    | inr _ => trivial
    | inl majorant =>
      obtain ⟨raw, rawOut, post⟩ :=
        smoothImprovementAdvanceTrial_out p Θ table one x e f a₀ s degree T q G χ Y ans
          ((Option.mem_def.mp ha) ▸ ho)
      cases raw with
      | inr cut =>
        simp only [smoothImprovementAdvance] at post
        split at post
        · cases post
        · cases h : tableImprovementEndpointTest (hg := hg) e table T cut degree <;>
            simp [h] at post
      | inl raw =>
        obtain ⟨S, _, reply, _, cert⟩ := smoothImprovementTrial_out p Θ table one x e f a₀ s q G χ Y ans rawOut
        cases reply with
        | inr v =>
          simp only [tableWrittenImprovementReply, Sum.elim_inr] at cert
          split at cert <;> cases cert
        | inl H =>
          simp only [tableWrittenImprovementReply, Sum.elim_inl] at cert
          split at cert
          · have rEq := Sum.inl.inj (Option.some.inj cert)
            subst raw
            have eq := Sum.inl.inj (Sum.inr.inj (Option.some.inj post))
            subst majorant
            simp only [Sum.elim_inr, Sum.elim_inl, goal, tableImprovementNormalize,
              writtenImprovementMajorant_scale]
            exact ⟨trivial, fun i j k => resetMetric_den_le (by unfold tableNormalizeGrid; positivity)
              _ _ _ i j k⟩
          · cases cert

set_option maxHeartbeats 850000 in
theorem smoothImprovementRound_normalized (p Θ : ℕ) [NeZero p] {N : ℕ} (D : Matrix (Fin N) (Fin n) ℚ)
    (table : Fin n → Fin n → Fin n → ℚ)
    (one : Fin n → ℚ) (x : WrittenLattice n δ) (e : Fin r ≃ SST ((2*j) • ω δ g)) (f : Fin u ≃ SST (j • ω δ g))
    (part : (a : AlphaEven hg (2*j)) → Fin (w a) ≃ SST a.1.nu) (a₀ s : ℚ)
    (φ G : WrittenCovariance (n := n) (r := r))
    (pieces : WrittenTableauMajorants n w) (scales : AlphaEven hg (2*j) → ℚ)
    (ans : AllowedAnswers (WrittenImprovementSig n)) {c : WrittenNormalizedMajorant n r}
    (out : (smoothImprovementRound p Θ D table one x e f part a₀ s φ G pieces scales).Out ans (some (.inl c))) :
    let T := (tableWrittenWeylLattice table one x ((2*j) • ω δ g) e).2
    c.2.2 = s/(Θ : ℚ)^2 ∧ ∀ i j k, (c.2.1 i j k).den ≤
      3*tableNormalizeGrid (n*p) table T (writtenImprovementRawScale Θ a₀ s) := by
  unfold smoothImprovementRound at out
  obtain ⟨u,_,hu⟩ := Alg.out_andThen.1 out
  unfold smoothImprovementComplete at hu
  obtain ⟨z,hz,post⟩ := Alg.out_andThen.1 hu
  have eq := Option.some.inj (Alg.out_step.1 post)
  cases z with
  | inr _ => cases eq
  | inl m =>
    have same : c = m := Sum.inl.inj eq
    subst m
    exact smoothImprovementSearch_normalized (hg := hg) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ans hz

end PrimeFiltration
