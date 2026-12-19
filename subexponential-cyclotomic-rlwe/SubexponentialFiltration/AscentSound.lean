import SubexponentialFiltration.AscentSpec

namespace SubexponentialFiltration

open QL QL.P01 QL.Descent Matrix Module NumberField PrimeFiltration OneField

set_option maxHeartbeats 1800000 in
/-- On any oracle transcript, an ascent return is majorized and integral.
A spurious Gaussian output is still decoded as an integral functional,
and a spurious child return still has to pass the exact form test. -/
theorem independentAscentTrial_sound {n r k D m : ℕ} [NeZero m]
    {K : Type} [Field K] [NumberField K] {F : IntermediateField ℚ K} [IsTotallyReal F]
    {θ : Basis (Fin n) ℚ F} {T : Fin n → Fin n → Fin n → ℚ}
    (hT : IsMultiplicationTable θ T) (one : Fin n → ℚ) (hOne : θ.equivFun.symm one = 1)
    (B : Basis (Fin n) ℤ (𝓞 F)) (hB : ∀ i, (B i : F) = θ i)
    (short : ∀ v : Place F, ∑ j, |v (θ j)| ≤ ((n*m : ℕ) : ℝ))
    (M : NLat F (Fin r)) (Z : Fin D → Fin r → Fin n → ℚ)
    (he : IsZBasis (sharpMod M.carrierModule) (fun j i => θ.equivFun.symm (Z j i)))
    (L : Fin k → Fin k → Fin r → ℚ) (cap : WrittenCovariance (n := n) (r := k))
    (q G : WrittenCovariance (n := n) (r := r)) (χ : Fin r → Fin n → ℚ)
    {R : ℕ} (hR : 0 < R) {X A s b c y z : ℚ}
    (hw : IsPow2 (R : ℚ) ∧ IsPow2 X ∧ 1 ≤ X)
    (ha : 1 ≤ A) (hy : 0 < y) (hz : 0 < z) (hc : 0 ≤ c)
    (coef : c ≤ 2/9*(1/(R : ℚ))) (norm : (R : ℚ)*y^2+z^2/R ≤ b)
    (ans : AllowedAnswers (WrittenImprovementSig n)) :
    let q₀ := q.map θ.equivFun.symm
    let G₀ := G.map θ.equivFun.symm
    let p := fun i => θ.equivFun.symm (χ i)
    let K₀ := q₀ + (c : F) • sqf p
    TotPos G₀ → p ≠ 0 → M.HasIntegralValues q₀ → TotPos K₀ →
    M.TraceCond (fun v => K₀.map v) G₀ s → p ∈ dualModule M.carrierModule →
    (∀ v, supFun (M.P v) (atPlace v p) ≤ z) →
    (∀ η, periodRoundingAccept T L cap 0 η →
      ∀ v, supFun (M.P v) (atPlace v (fun i => θ.equivFun.symm (η i))) ≤ y) →
    (independentAscentTrial m R X A s b T one Z L cap q G χ).Sure ans (fun out =>
      ∀ form ∈ out, M.IsMajorized
        ⟨form.1.map θ.equivFun.symm, form.2.1.map θ.equivFun.symm, form.2.2⟩) := by
  classical
  intro q₀ G₀ p K₀ gPos nz int pos trace pmem hχ accepts out hOut form hform
  unfold independentAscentTrial Alg.andThen at hOut
  obtain ⟨o,ho,done⟩ := Alg.out_bind.mp hOut
  obtain ⟨S,hs,test⟩ := Alg.out_bind.mp ho
  rw [Alg.out_step] at test
  by_cases pass : periodRoundingAccept T L cap 0 S.2.1
  · rw [ite_eq_left pass] at test
    subst o
    change (do
      let w ← Alg.step [] ((R : ℚ),S.2.2,X)
      let answer : WrittenPlaneReply n ← Alg.ask (S := WrittenImprovementSig n) (.inr w)
      Alg.step [] (answer.elim
        (fun H => if tablePlaneFormAccept T one A w H
          then some (independentMajorant T R (3/2*A*X) s b q G χ S H) else none)
        (fun _ => none))).Out ans out at done
    obtain ⟨w,hwstep,rest⟩ := Alg.out_bind.mp done
    have wEq := Alg.out_step.mp hwstep
    subst w
    obtain ⟨H,_,hDone⟩ := Alg.out_bind.mp rest
    have hEq := (Alg.out_step.mp hDone).symm.trans (Option.mem_def.mp hform)
    cases H with
    | inl a =>
      dsimp only [Sum.elim_inl] at hEq
      split at hEq
      · rename_i accept
        obtain rfl := Option.some.inj hEq
        obtain ⟨v, _, vEq⟩ := Alg.out_bind.mp (Alg.out_inl.mp hs)
        have sampleEq := Alg.out_step.mp vEq
        subst S
        let S := independentShearOutput m R T one Z q G χ v
        obtain ⟨⟨a₀,hInt,shift,_⟩, transEq, same, low, high⟩ :=
          independentShearOutput_spec hT one hOne B hB short Z q G χ hR v gPos nz
        let ξ := fun i => θ.equivFun.symm (S.1 i)
        let P := primePowerShearBase (n*m^2) G₀
        have dual : ξ ∈ dualModule M.carrierModule := by
          change ξ = _ at shift
          rw [shift]
          exact sub_mem (he.ofCoordsOn_mem v) (Submodule.smul_mem _ (⟨a₀,hInt⟩ : 𝓞 F) pmem)
        have circEq : (fun i => θ.equivFun.symm (S.2.1 i)) = ξ - (ξ ⬝ᵥ axis P p) • p :=
          transEq.trans same.symm
        exact independentMajorant_spec hT one hOne B hB M q G χ S a ha hy hz hc coef norm
          hw accept int pos trace dual pmem circEq (accepts _ pass) hχ low high
      · contradiction
    | inr a => contradiction
  · rw [ite_eq_right pass] at test
    subst o
    have eq : out = none := Alg.out_pure.mp done
    rw [eq] at hform
    contradiction

end SubexponentialFiltration
