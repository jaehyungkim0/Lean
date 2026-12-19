import PrimeFiltration.SmoothTotientTableauRounding
import PrimeFiltration.PeriodTableauTerminalProgramSpec

namespace PrimeFiltration

open QL QL.P01 QL.Square QL.Shape QL.Descent Matrix Module NumberField OneField
open scoped ENNReal MatrixOrder

section

variable {n δ g j r : ℕ} {hg : g ∈ Set.Ioo 0 δ} {s : AlphaEven hg (2*j) → ℕ}

/-- Finish a covariance history with bounded high-shape rounding, returning
the written integral correction and its written trace majorant. -/
noncomputable def smoothTableauTerminalAlg
    (p batch : ℕ) (T : Fin n → Fin n → Fin n → ℚ) (one : Fin n → ℚ) (x : WrittenLattice n δ)
    (e : Fin r ≃ SST ((2*j) • ω δ g))
    (f : (a : AlphaEven hg (2*j)) → Fin (s a) ≃ SST a.1.nu)
    (lam₀ : ℚ) (F Ψ K : Matrix (Fin r) (Fin r) (Fin n → ℚ))
    (history : List (Matrix (Fin r) (Fin r) (Fin n → ℚ)))
    (major : WrittenTableauMajorants n s) (ρ : AlphaEven hg (2*j) → ℚ) :
    let Mat := Matrix (Fin r) (Fin r) (Fin n → ℚ)
    Alg SamplingAndCoins (Option (Mat × Mat)) :=
  let H := tableWrittenWeylMetric T one x.2 ((2*j) • ω δ g) e
  let P := rationalTableauProject hg e
  let B := writtenTableauHighSet hg j
  let X := writtenTableauTerminalTarget P lam₀ H F Ψ K history
  let Q := (recomputeTableauState P K history).2
  (smoothTableauRoundingLoop p T one x e f B X major ρ).bind fun o =>
    Alg.step [] (o.map fun χ =>
      let integral := F + writtenTableauRounded e f B χ
      (integral, ((2 * (history.length * batch) : ℕ) : ℚ) • Q +
        ((2*r : ℕ) : ℚ) • (integral + Ψ - Q)))

end

variable {p n δ g j r D : ℕ} {hg : g ∈ Set.Ioo 0 δ} {s : AlphaEven hg (2*j) → ℕ}
    [NeZero p] {K₀ : Type} [Field K₀] [NumberField K₀] [IsCyclotomicExtension {p} ℚ K₀]
    {ζ : K₀} {E : IntermediateField ℚ K₀} {θ : Basis (Fin n) ℚ E}
    {T : Fin n → Fin n → Fin n → ℚ}
    [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound] [IsTotallyReal E]

set_option maxHeartbeats 2800000 in
/-- The bounded written terminal stage yields the intrinsic integral
correction and trace condition from an accepted covariance history and
the stated shape scales. -/
theorem smoothTableauTerminalAlg_spec (hz : IsPrimitiveRoot ζ p)
    (B₀ : Basis (Fin n) ℤ (𝓞 E)) (hB₀ : ∀ i, (B₀ i : E) = θ i)
    (hT : IsMultiplicationTable θ T) (one : Fin n → ℚ) (hOne : θ.equivFun.symm one = 1)
    (x : WrittenLattice n δ) (U : LatData E (Fin δ)) (hx : IsEncodingOf θ x U.lat)
    (v₀ : Place E) (hj : 2 ≤ j) (e : Fin r ≃ SST ((2*j) • ω δ g))
    (f : (a : AlphaEven hg (2*j)) → Fin (s a) ≃ SST a.1.nu)
    (F Ψ K : Matrix (Fin r) (Fin r) (Fin n → ℚ))
    (history : List (Matrix (Fin r) (Fin r) (Fin n → ℚ)))
    {batch : ℕ} {b lam₀ S : ℚ}
    (inv : TableauSumInv (calculus U hg j) batch b (decodeTableauForm θ e K)
      (fun l => decodeTableauForm θ e (history.getD l 0)) history.length)
    (hb : 0 ≤ b) (hlam : 0 < lam₀) (hS : 0 < S) (hm : 0 < history.length*batch)
    (symm : (decodeTableauForm θ e K).IsSymm)
    (integral : (calculus U hg j).L.HasIntegralValues (decodeTableauForm θ e F))
    (inHigh : decodeTableauForm θ e K + (3*lam₀ : ℚ) • (calculus U hg j).L.T -
      decodeTableauForm θ e Ψ - decodeTableauForm θ e F ∈ (calculus U hg j).high)
    {d : ℝ} (init : ∀ v : Place E, NormLe ((calculus U hg j).L.T.map v)
      (((calculus U hg j).proj (decodeTableauForm θ e K)).map v) d)
    (small : ((2:ℝ)^history.length)⁻¹ * (d + (b:ℝ)/2^5) ≤ lam₀)
    (budget : 2 * ((history.length*batch : ℕ) : ℝ) * ((batch : ℝ)*b) + (2*r : ℝ) * (5*lam₀) ≤ S)
    (G : WrittenTableauMajorants n s) (ρ : AlphaEven hg (2*j) → ℚ)
    (major : (a : AlphaEven hg (2*j)) → MForm E (SST a.1.nu))
    (bound : ∀ a ∈ writtenTableauHighSet hg j, (s a)*n ≤ D)
    (good : ∀ a ∈ writtenTableauHighSet hg j, ((calculus U hg j).fil.L a).IsMajorized (major a))
    (a₀ : ∀ a ∈ writtenTableauHighSet hg j, (G a).1.map θ.equivFun.symm = (major a).φ.submatrix (f a) (f a))
    (aG : ∀ a ∈ writtenTableauHighSet hg j, (G a).2.map θ.equivFun.symm = (major a).G.submatrix (f a) (f a))
    (hρ : ∀ a ∈ writtenTableauHighSet hg j, latticeRoundingTheta (n*p) (finrank ℚ E) (calculus U hg j).nZ *
      Real.sqrt (major a).s * (calculus U hg j).fil.ε a ≤ ρ a)
    (roundCap : (2 * ∑ a ∈ writtenTableauHighSet hg j, (ρ a : ℝ)) ≤ lam₀)
    (answers : AllowedAnswers SamplingAndCoins) :
    let C := calculus U hg j
    let alg := smoothTableauTerminalAlg p batch T one x e f lam₀ F Ψ K history G ρ
    alg.Abides answers (OnInstance D) (fun o => ∀ res ∈ o,
      let F' := decodeTableauForm θ e res.1
      let Q := decodeTableauForm θ e res.2
      let K' := F' + decodeTableauForm θ e Ψ
      C.L.HasIntegralValues F' ∧ F' - decodeTableauForm θ e F ∈ C.high ∧
        TotLe ((lam₀ : E) • C.L.T) K' ∧ C.L.TraceCond (fun v => K'.map v) Q S) ∧
    alg.prob gauss (· = none) ≤ 1/4 := by
  classical
  let C := calculus U hg j
  let valid := valid_calculus U hg j hj
  let H := tableWrittenWeylMetric T one x.2 ((2*j) • ω δ g) e
  let P := rationalTableauProject hg e
  let B := writtenTableauHighSet hg j
  let X := writtenTableauTerminalTarget P lam₀ H F Ψ K history
  let Q := (recomputeTableauState P K history).2
  let K₁ := decodeTableauForm θ e K
  let Q' := (tableauSum C K₁ (fun l => decodeTableauForm θ e (history.getD l 0)) history.length).2
  let Y := tableauTerminalTarget C lam₀ (decodeTableauForm θ e F) (decodeTableauForm θ e Ψ) K₁ Q'
  let loop := smoothTableauRoundingLoop p T one x e f B X G ρ
  have hP : C.projMat.submatrix (Prod.map e e) (Prod.map e e) = (P.map (Rat.cast : ℚ → E))ᵀ := rfl
  have hH : H.map θ.equivFun.symm = C.L.T.submatrix e e := by
    have h := tableWrittenWeylMetric_eq hT one hOne x.2 ((2*j) • ω δ g) e
    rw [primePowerLatDataMetric_eq x U hx v₀] at h
    exact h
  have eqX : X.map θ.equivFun.symm = Y.submatrix e e :=
    writtenTableauTerminalTarget_eq C valid θ e P hP lam₀ H F Ψ K hH history
  have eqQ : Q.map θ.equivFun.symm = Q'.submatrix e e :=
    (recomputeTableauState_eq C valid θ e P hP K history).2
  have checked := smoothTableauRoundingLoop_spec hz B₀ hB₀ hT one hOne x U hx v₀ hj e f B X Y eqX
    G ρ major bound good a₀ aG hρ answers
  let ret (χ : WrittenTableauFunctionals n s) :=
    let R := F + writtenTableauRounded e f B χ
    (R, ((2 * (history.length * batch) : ℕ) : ℚ) • Q + ((2*r : ℕ) : ℚ) • (R + Ψ - Q))
  have count : Fintype.card (SST ((2*j) • ω δ g)) = r := by
    simpa using (Fintype.card_congr e).symm
  have hbudget : 2 * ((history.length*batch : ℕ) : ℝ) * ((batch : ℝ)*b) +
      (2 * Fintype.card (SST ((2*j) • ω δ g)) : ℝ) * (5*lam₀) ≤ S := by
    rw [count]
    exact budget
  dsimp only [smoothTableauTerminalAlg]
  refine ⟨⟨?_, checked.1.asks.bind fun _ _ => Alg.Asks.step⟩, ?_⟩
  · intro o out M success
    obtain ⟨o', pre, post⟩ := Alg.out_bind.mp out
    have eq : o'.map ret = o := (Alg.out_step.mp post).symm
    cases o' with
    | none => simp [← eq] at success
    | some χ =>
      have hout : ret χ = M := Option.some.inj (eq.trans success)
      subst M
      have passed := checked.1.sure _ pre χ rfl
      have result := tableauTerminalRound_spec C valid inv hb hlam hS hm v₀ symm
        (decodeTableauForm θ e F) (decodeTableauForm θ e Ψ) integral inHigh init small hbudget roundCap passed
      let R := C.fil.rounded B (fun a i => θ.equivFun.symm (χ a ((f a).symm i)))
      have eqR : (writtenTableauRounded e f B χ).map θ.equivFun.symm = R.submatrix e e :=
        writtenTableauRounded_eq U θ e f B χ
      have read (W : Matrix (Fin r) (Fin r) (Fin n → ℚ)) (M : Matrix _ _ E)
          (eq : W.map θ.equivFun.symm = M.submatrix e e) : decodeTableauForm θ e W = M := by
        apply Matrix.ext
        intro i l
        simpa only [decodeTableauForm, Matrix.map_apply, submatrix_apply, e.apply_symm_apply] using
          congrFun₂ eq (e.symm i) (e.symm l)
      have form : decodeTableauForm θ e (ret χ).1 = decodeTableauForm θ e F + R := by
        apply Matrix.ext
        intro i l
        simp only [ret, decodeTableauForm, Matrix.add_apply, map_add]
        exact congrArg ((decodeTableauForm θ e F) i l + ·)
          (congrFun₂ (read _ _ eqR) i l)
      have second : decodeTableauForm θ e (ret χ).2 =
          tableauTraceMajorant (history.length*batch) Q'
            (decodeTableauForm θ e (ret χ).1 + decodeTableauForm θ e Ψ) := by
        apply Matrix.ext
        intro i l
        simp only [ret, tableauTraceMajorant, count, decodeTableauForm,
          Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, map_add, map_sub, map_smul]
        rw [show θ.equivFun.symm (Q (e.symm i) (e.symm l)) = Q' i l
          from congrFun₂ (read _ _ eqQ) i l]
      rw [second, form]
      exact result
  · change (loop.bind fun o => Alg.step [] (o.map ret)).prob gauss (· = none) ≤ _
    rw [Alg.prob_bind_step]
    have eq (o : Option (WrittenTableauFunctionals n s)) : (o.map ret = none) = (o = none) := by
      cases o <;> simp
    simpa only [eq] using checked.2

end PrimeFiltration
