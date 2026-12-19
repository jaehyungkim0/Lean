import PrimeFiltration.SmoothTotientImprovementDrawSpec
import PrimeFiltration.TableImprovementFormSpec
import PrimeFiltration.PeriodImprovementTrialSpec

namespace PrimeFiltration

open QL QL.P01 QL.Shape QL.Square QL.Descent Matrix NumberField Module OneField

noncomputable def tableWrittenImprovementReply {n r : ℕ} (T : Fin n → Fin n → Fin n → ℚ) (one : Fin n → ℚ)
    (Θ : ℕ) (a₀ s : ℚ) (q G : WrittenCovariance (n := n) (r := r)) (χ : Fin r → Fin n → ℚ)
    (X : Submodule ℤ (Fin r → Fin n → ℚ)) (S : WrittenImprovementSample n r) :
    WrittenPlaneReply n → Option (WrittenImprovementTrialResult n r) := by
  classical
  let w := writtenImprovementPlaneQuery Θ S.2.2
  exact Sum.elim
    (fun H => if tablePlaneFormAccept T one a₀ w H
      then some (.inl (writtenImprovementMajorant T Θ a₀ s q G χ S H)) else none)
    (fun z => if tablePlaneLineAccept T one w z
      then some (.inr (writtenImprovementCut T X S.1 χ z)) else none)


/-- The bounded improvement trial with its written sampling and plane
queries. The successful form output is the majorant before normalization. -/
noncomputable def smoothImprovementTrial {n r u δ g j : ℕ} [Part3.Apps] [Pow2Rule]
    (p Θ : ℕ) (T : Fin n → Fin n → Fin n → ℚ) (one : Fin n → ℚ) (x : WrittenLattice n δ)
    (e : Fin r ≃ SST ((2*j) • ω δ g)) (f : Fin u ≃ SST (j • ω δ g))
    (a₀ s : ℚ) (q G : WrittenCovariance (n := n) (r := r)) (χ : Fin r → Fin n → ℚ)
    (X : Submodule ℤ (Fin r → Fin n → ℚ)) :
    Alg (WrittenImprovementSig n) (Option (WrittenImprovementTrialResult n r)) :=
  (smoothImprovementDraw p Θ T one x e f s q G χ).inl.andThen fun sample => do
    let w ← Alg.step [] (writtenImprovementPlaneQuery Θ sample.2.2)
    let answer : WrittenPlaneReply n ← Alg.ask (S := WrittenImprovementSig n) (Sum.inr w)
    Alg.step [] (tableWrittenImprovementReply T one Θ a₀ s q G χ X sample answer)

variable {n r u δ g j : ℕ} [Part3.Apps] [Pow2Rule]

theorem smoothImprovementTrial_out (p Θ : ℕ) (T : Fin n → Fin n → Fin n → ℚ) (one : Fin n → ℚ) (x : WrittenLattice n δ)
    (e : Fin r ≃ SST ((2*j) • ω δ g)) (f : Fin u ≃ SST (j • ω δ g))
    (a₀ s : ℚ) (q G : WrittenCovariance (n := n) (r := r)) (χ : Fin r → Fin n → ℚ)
    (X : Submodule ℤ (Fin r → Fin n → ℚ)) (answers : AllowedAnswers (WrittenImprovementSig n))
    {out : WrittenImprovementTrialResult n r}
    (h : (smoothImprovementTrial p Θ T one x e f a₀ s q G χ X).Out answers (some out)) :
    ∃ S : WrittenImprovementSample n r,
      (smoothImprovementDraw p Θ T one x e f s q G χ).Out (fun a => answers (.inl a)) (some S) ∧
      ∃ a : WrittenPlaneReply n, answers (.inr (writtenImprovementPlaneQuery Θ S.2.2)) a ∧
        tableWrittenImprovementReply T one Θ a₀ s q G χ X S a = some out := by
  unfold smoothImprovementTrial at h
  obtain ⟨S, hS, trial⟩ := Alg.out_andThen.1 h
  refine ⟨S, Alg.out_inl.1 hS, ?_⟩
  obtain ⟨w, queryOut, rest⟩ := Alg.out_bind.mp trial
  obtain rfl := Alg.out_step.mp queryOut
  obtain ⟨a, aOut, result⟩ := Alg.out_bind.mp rest
  exact ⟨a, Alg.out_ask.1 aOut, (Alg.out_step.mp result).symm⟩


variable {p Θ D : ℕ} [NeZero p] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {E : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ E}
    {T : Fin n → Fin n → Fin n → ℚ} [IsTotallyReal E] [Pow2Rule.Sound]

set_option maxHeartbeats 2600000 in
/-- Every result accepted by the actual written trial either improves the
majorant or gives an exact cut preserving every positive witness. -/
theorem smoothImprovementTrial_correct (hz : IsPrimitiveRoot ζ p)
    (B : Basis (Fin n) ℤ (𝓞 E)) (hB : ∀ i, (B i : E) = θ i)
    (short : ∀ v : Place E, ∑ j, |v (θ j)| ≤ (n*p : ℝ))
    (hT : IsMultiplicationTable θ T) (one : Fin n → ℚ) (hOne : θ.equivFun.symm one = 1)
    (x : WrittenLattice n δ) (U : LatData E (Fin δ)) (hx : IsEncodingOf θ x U.lat)
    (v₀ : Place E) (hg : g ∈ Set.Ioo 0 δ) (hj : 2 ≤ j) (bound : r*n ≤ D)
    (e : Fin r ≃ SST ((2*j) • ω δ g)) (f : Fin u ≃ SST (j • ω δ g))
    (q G : WrittenCovariance (n := n) (r := r)) (χ : Fin r → Fin n → ℚ)
    {s a₀ : ℚ} (hs : 0 < s) (ha₀ : 1 ≤ a₀) (haΘ : a₀ ≤ Θ)
    (pol : IsPow2 (Θ : ℚ)) (large : 264 ≤ Θ)
    (axisBudget : 2048*((n*p^2 : ℕ) : ℝ)*(finrank ℚ E : ℝ)^2 ≤ 9*(Θ : ℝ))
    (tailBudget : let C := calculus U hg j
      2^(2*C.t)*Real.log (80*(finrank ℚ E : ℝ)*C.nZ)*
        (128*((n*p^2 : ℕ) : ℝ)*(finrank ℚ E : ℝ)^2) ≤ Θ)
    (quadric : PeriodQuadricResult (calculus U hg j) Θ (periodQuadricLevel Θ s) (periodQuadricCenterScale Θ s)
      (fun i => θ.equivFun.symm (χ (e.symm i))) (decodeTableauForm θ e q) (decodeTableauForm θ e G))
    (X : Submodule ℤ (Fin r → Fin n → ℚ)) (answers : AllowedAnswers (WrittenImprovementSig n)) :
    let C := calculus U hg j
    let H := Metric.ofE _ (periodImprovementLinePositive (by omega : 0 < Θ) hs quadric)
    let trial := smoothImprovementTrial p Θ T one x e f a₀ s q G χ X
    trial.Sure answers (fun o => ∀ out ∈ o, out.elim
      (fun out =>
        let val : MForm E (SST ((2*j) • ω δ g)) :=
          ⟨decodeTableauForm θ e out.1, decodeTableauForm θ e out.2.1, out.2.2⟩
        C.L.IsMajorized val ∧ 4*val.s ≤ s/(Θ : ℚ)^2)
      (fun Y =>
        let read := periodReadTableau θ e
        Y ≤ X ∧ ∀ y ∈ X.map read, y ≠ 0 → 0 < H.degree (C.L.line y).1 →
          y ∈ Y.map read ∧ C.Pure y ∧
            Real.log (periodQuadricMass Θ s : ℝ) < 2*C.L.metric.degree (C.L.line y).1)) := by
  classical
  intro C H trial o oOut out outMem
  let scale := n*p^2
  have Θpos : 0 < Θ := by omega
  have valid := valid_calculus U hg j hj
  obtain ⟨S, SOut, reply, _, result⟩ := smoothImprovementTrial_out p Θ T one x e f
    a₀ s q G χ X answers (outMem ▸ oOut)
  obtain ⟨draw, _⟩ := smoothImprovementDraw_spec hz B hB short hT one hOne x U hx v₀
    hg hj bound e f q G χ hs Θpos axisBudget tailBudget quadric (fun a => answers (.inl a))
  obtain ⟨dual, eta, small, lo, hi⟩ := draw.sure _ SOut S (by simp)
  let w := writtenImprovementPlaneQuery Θ S.2.2
  let χ₀ := fun i => θ.equivFun.symm (χ (e.symm i))
  let ξ := fun i => θ.equivFun.symm (S.1 (e.symm i))
  let η := fun i => θ.equivFun.symm (S.2.1 (e.symm i))
  let P := primePowerShearBase scale (decodeTableauForm θ e G)
  have lower : TotLe (((2/3 : ℚ) : E) • RankTwo.gram ((Θ : ℚ)^11) (ξ ⬝ᵥ axis P χ₀))
      (RankTwo.gram ((Θ : ℚ)^11) (θ.equivFun.symm S.2.2)) := by
    simpa only [Nat.cast_pow] using lo
  have upper : TotLe (RankTwo.gram ((Θ : ℚ)^11) (θ.equivFun.symm S.2.2))
      (((3/2 : ℚ) : E) • RankTwo.gram ((Θ : ℚ)^11) (ξ ⬝ᵥ axis P χ₀)) := by
    simpa only [Nat.cast_pow] using hi
  have small' : AbsLe (C.lift₀ η) (((((Θ : ℚ)*periodQuadricRoot Θ s) : ℚ) : E) • C.L'.T) := by
    rw [show η = circ P χ₀ ξ from eta]
    exact small
  unfold tableWrittenImprovementReply at result
  cases reply with
  | inl F =>
    change (if tablePlaneFormAccept T one a₀ w F then
      some (Sum.inl (writtenImprovementMajorant T Θ a₀ s q G χ S F)) else none) = some out at result
    split at result
    · rename_i test
      have eq := Option.some.inj result
      subst out
      exact tableImprovementForm_spec hT one hOne B hB scale valid e pol large hs ha₀ haΘ q G χ S F quadric
        dual eta small' lower upper test
    · contradiction
  | inr z =>
    change (if tablePlaneLineAccept T one w z then
      some (Sum.inr (writtenImprovementCut T X S.1 χ z)) else none) = some out at result
    split at result
    · rename_i test
      have eq := Option.some.inj result
      subst out
      refine ⟨inf_le_left, ?_⟩
      intro y hy hy₀ positive
      let plane := writtenImprovementPlaneRead θ Θ pol S.2.2
      have hR : plane.r = (Θ : ℚ)^11 := by change ((Θ^11 : ℕ) : ℚ) = _; rw [Nat.cast_pow]
      have hX : plane.x = (Θ : ℚ)^4 := by change ((Θ^4 : ℕ) : ℚ) = _; rw [Nat.cast_pow]
      have near : TotLe (((2/3 : ℚ) : E) • RankTwo.gram ((Θ : ℚ)^11) (ξ ⬝ᵥ axis P χ₀)) plane.gram := by
        change TotLe _ (RankTwo.gram plane.r (θ.equivFun.symm S.2.2))
        rwa [hR]
      have ok := (tablePlaneLineAccept_iff hT one hOne B hB Θ pol S.2.2 z).1 test
      obtain ⟨pure, deg, gone⟩ := periodImprovementLine_preserves_of_base P valid hs large quadric
        dual hy₀ positive small plane hR hX near (θ.equivFun.symm z) ok
      have cut := primePowerImprovementCut_map hT e X S.1 χ z
      refine ⟨?_, pure, deg⟩
      rw [cut]
      exact ⟨hy,gone⟩
    · contradiction

end PrimeFiltration
