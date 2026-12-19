import SubexponentialFiltration.BinaryImproveAsks
import SubexponentialFiltration.ValueAscentAsks
import SubexponentialFiltration.WeakPlaneStageCost
import SubexponentialFiltration.ValueProbe

namespace SubexponentialFiltration

open QL QL.P01 QL.Shape PrimeFiltration OneField Matrix Module NumberField

theorem liftShearCall_sampling {n D : ℕ} {α : Type} {t : Alg (WrittenImprovementSig n) α}
    (T : Fin n → Fin n → Fin n → ℚ) (one : Fin n → ℚ) (ans : AllowedAnswers (PlaneBodySig n))
    (h : t.Asks ⊤ (Sum.elim (OnInstance D) (fun _ => True))) :
    (t.subst (liftShearCall T one)).Asks ans (Sum.elim (OnInstance D) (fun _ => True)) := by
  refine Alg.Asks.subst (fun _ _ _ => trivial) h ?_
  intro r good
  cases r with
  | inl r => exact Alg.Asks.ask good
  | inr r => exact (Alg.Asks.ask (by trivial)).bind (fun _ _ => .step)

private theorem acceptedWrittenSeed {n : ℕ} {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    {θ : Basis (Fin n) ℚ F} {T : Fin n → Fin n → Fin n → ℚ}
    (B : Basis (Fin n) ℤ (𝓞 F)) (hB : ∀ i, (B i : F) = θ i)
    (table : IsMultiplicationTable θ T) (U : LatData F (Fin 2)) (x : WrittenLattice n 2)
    (enc : IsEncodingOf θ x U.lat) (v₀ : Place F) (A : ℕ) {X : ℚ}
    (hA : 0 < A) (hX : 1 ≤ X) (H : WrittenPlaneForm n)
    (guard : generalFormAccept T x (A : ℚ) X H) :
    let seed := writtenPlaneSeed x H (2*A*X)
    (U.weylN (1 • ω 2 1)).IsMajorized (decodeWeylMajorant θ ⟨_,seed⟩).2 ∧ seed.2.2 ≤ 2*A*X := by
  obtain ⟨int,_,upper⟩ := (generalFormAccept_iff table B hB x U enc v₀ H A X
    (writtenParentRows_span x enc)).mp guard
  have hi : TotLe (H.map θ.equivFun.symm) (((2*A*X/2 : ℚ) : F) • U.T) := by
    simpa only [show (2*(A : ℚ)*X/2) = A*X by ring] using upper
  have scale : (0 : ℚ) < 2*A*X := by have := zero_lt_one.trans_le hX; positivity
  exact (writtenPlaneSeed_spec θ U x enc v₀ H _ scale int hi).imp_right Eq.le

set_option maxHeartbeats 1900000 in
theorem weakPlaneStage_asks [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]
    {n m J A R : ℕ} [NeZero m]
    {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {m} ℚ K]
    {ζ : K} {F : IntermediateField ℚ K} [IsTotallyReal F]
    {θ : Basis (Fin (n+1)) ℚ F} {T : Fin (n+1) → Fin (n+1) → Fin (n+1) → ℚ}
    (root : IsPrimitiveRoot ζ m) (B : Basis (Fin (n+1)) ℤ (𝓞 F)) (hB : ∀ i, (B i : F) = θ i)
    (D₀ : Matrix (Fin (root.powerBasis ℚ).dim) (Fin (n+1)) ℚ)
    (cols : ∀ i, D₀.col i = (root.powerBasis ℚ).basis.equivFun ((B i : F) : K))
    (short : ∀ (v : Place F) i, |v (B i : F)| ≤ m)
    (table : IsMultiplicationTable θ T) (one : Fin (n+1) → ℚ) (unit : θ.equivFun.symm one = 1)
    (U : LatData F (Fin 2)) (x : WrittenLattice (n+1) 2) (enc : IsEncodingOf θ x U.lat)
    (v₀ : Place F) (hJ : 1 ≤ J) (hR : 1 ≤ R) (dim : R^4 = 2*J) (large : R^4 ≤ A)
    (dyadic : IsPow2 (A : ℚ)) (degree : U.lat.deg ≤ 0) {X : ℚ} (hX : 1 ≤ X)
    (next : ℚ) (ans : AllowedAnswers (PlaneBodySig (n+1))) :
    (weakPlaneStage m J A R next D₀ T one (x,X)).Asks ans
      (Sum.elim (OnInstance ((4*J+1)*(n+1))) (fun _ => True)) := by
  unfold weakPlaneStage
  refine Alg.Asks.andThen ((Alg.Asks.ask trivial).bind (fun _ _ => Alg.Asks.step)).tries fun H out => ?_
  obtain ⟨a,_,accepted⟩ := Alg.out_bind.mp (Alg.out_tries out)
  have guard := ((guardGeneralForm_sound T x (A : ℚ) X a ans) _ accepted H rfl).2
  have ⟨good,cap⟩ := acceptedWrittenSeed B hB table U x enc v₀ A
    ((pow_pos hR (n := 4)).trans_le large) hX H guard
  have raw := binaryImprove_asks (c := 18) (attempts := binaryAttempts J)
    root B hB D₀ cols short table one unit U x enc v₀ hJ hR dim large dyadic degree hX
    (writtenPlaneSeed x H (2*A*X)) good cap ⊤
  exact (liftShearCall_sampling T one ans raw).bind (fun _ _ => .step)

set_option maxHeartbeats 1900000 in
theorem valueProbeBody_asks [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]
    {n m J A j₀ : ℕ} [NeZero m]
    {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {m} ℚ K]
    {ζ : K} {F : IntermediateField ℚ K} [IsTotallyReal F]
    {θ : Basis (Fin (n+1)) ℚ F} {T : Fin (n+1) → Fin (n+1) → Fin (n+1) → ℚ}
    (root : IsPrimitiveRoot ζ m) (B : Basis (Fin (n+1)) ℤ (𝓞 F)) (hB : ∀ i, (B i : F) = θ i)
    (D₀ : Matrix (Fin (root.powerBasis ℚ).dim) (Fin (n+1)) ℚ)
    (cols : ∀ i, D₀.col i = (root.powerBasis ℚ).basis.equivFun ((B i : F) : K))
    (short : ∀ (v : Place F) i, |v (B i : F)| ≤ m)
    (table : IsMultiplicationTable θ T) (one : Fin (n+1) → ℚ) (unit : θ.equivFun.symm one = 1)
    (U : LatData F (Fin 2)) (x : WrittenLattice (n+1) 2) (enc : IsEncodingOf θ x U.lat)
    (v₀ : Place F) (hJ : 1 ≤ J) (hA : 1 ≤ A) (dyadic : IsPow2 (A : ℚ))
    (degree : U.lat.deg ≤ 0) {X : ℚ} (hX : 1 ≤ X)
    (grow : ∀ j, 2 ≤ j → j ≤ J → ((2*j : ℕ) : ℝ) ≤
      binarySchedule A (valueRatio (stageCalibration m (n+1) J (determinantAmplitude (n+1) m)) A (n+1) j₀) (j-1))
    (large : 800*(stageCalibration m (n+1) J (determinantAmplitude (n+1) m) : ℝ)^5*(A : ℝ)^2 ≤ √(2*(j₀ : ℝ)))
    (ans : AllowedAnswers (PlaneBodySig (n+1))) :
    (valueProbeBody m J A j₀ D₀ T one x X).Asks ans
      (Sum.elim (OnInstance ((4*J+1)*(n+1))) (fun _ => True)) := by
  unfold valueProbeBody
  refine Alg.Asks.andThen ((Alg.Asks.ask trivial).bind (fun _ _ => Alg.Asks.step)).tries fun H out => ?_
  obtain ⟨a,_,accepted⟩ := Alg.out_bind.mp (Alg.out_tries out)
  have guard := ((guardGeneralForm_sound T x (A : ℚ) X a ans) _ accepted H rfl).2
  have ⟨good,cap⟩ := acceptedWrittenSeed B hB table U x enc v₀ A (Nat.succ_le_iff.mp hA) hX H guard
  have raw := valueAscent_asks root B hB D₀ cols short table one unit U x enc v₀ hJ hA dyadic degree hX
    (writtenPlaneSeed x H (2*A*X)) good cap grow large ⊤
  unfold readValueTensor
  exact liftShearCall_sampling T one ans (raw.bind (fun _ _ => .step))

end SubexponentialFiltration
