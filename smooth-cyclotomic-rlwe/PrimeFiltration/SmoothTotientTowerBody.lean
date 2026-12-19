import PrimeFiltration.SmoothTotientPlaneOracle

namespace PrimeFiltration

open QL QL.P01 QL.RankTwo QL.Boot QL.Approx Matrix Module NumberField OneField

variable {p cap n m : ℕ} [NeZero p] [NeZero m] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F L : IntermediateField ℚ K}
    [IsTotallyReal F] [IsTotallyReal L]
    {α : Basis (Fin (n+1)) ℚ F} {β : Basis (Fin m) ℚ L}
    [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]

/-- The written recursive step forwards its plane calls to the interface
for the next lower field in the tower. -/
noncomputable def smoothTowerBody
    (T : Fin m → Fin m → Fin m → ℚ) (V : Fin (n+1) → Fin (n+1) → Fin (n+1) → ℚ)
    (E : Matrix (Fin m) (Fin (n+1)) ℚ) {e : ℕ} (D₀ : Matrix (Fin e) (Fin (n+1)) ℚ)
    (one : Fin m → ℚ) (oneChild : Fin (n+1) → ℚ)
    (q : SmoothPlaneQuery p cap m) :
    Alg (SamplingAndCoins ⊞ smoothPlaneSig p cap (n+1)) (WrittenPlaneReply m) := by
  classical
  let out := smoothTowerInput T V E one oneChild q.1.1 q.1.2
  exact if size : ParOk (primePowerCalibration cap p (n+1), 2*out.1, 1) then
    let h := primePowerTowerQuality_le_callTheta (NeZero.pos p) (Nat.succ_pos n) size
    ((smoothTowerStep (α := α) (p := p) (cap := cap) T V E D₀ one oneChild q.1.1 q.1.2
      (primePowerTowerQuality p cap : ℚ)).subst (smoothPlaneForward (primePowerCallTheta_pow size) h)).bind
        fun o => pure (o.getD (.inr 0))
  else pure (.inr 0)

set_option maxHeartbeats 4300000 in
theorem smoothTowerBody_sure
    {T : Fin m → Fin m → Fin m → ℚ} {V : Fin (n+1) → Fin (n+1) → Fin (n+1) → ℚ}
    {E : Matrix (Fin m) (Fin (n+1)) ℚ}
    (hz : IsPrimitiveRoot ζ p) (hp : 2 < p) (incl : F ≤ L)
    (BA : Basis (Fin (n+1)) ℤ (𝓞 F)) (bA : ∀ i, (BA i : F) = α i)
    (BB : Basis (Fin m) ℤ (𝓞 L)) (bB : ∀ i, (BB i : L) = β i)
    (short : ∀ (v : Place F) j, |v (α j)| ≤ (p : ℝ)) (degree : n+1 ≤ p)
    (bounded : ∀ j (w : Place L), |w (β j)| ≤ (p : ℝ))
    (D₀ : Matrix (Fin (hz.powerBasis ℚ).dim) (Fin (n+1)) ℚ)
    (cols : ∀ i, D₀.col i = (hz.powerBasis ℚ).basis.equivFun ((BA i : F) : K))
    (one : Fin m → ℚ) (hOne : β.equivFun.symm one = 1)
    (oneChild : Fin (n+1) → ℚ) (hChild : α.equivFun.symm oneChild = 1)
    (hT : IsMultiplicationTable β T) (hV : IsMultiplicationTable α V)
    (hE : ∀ i j, E i j = β.repr (IntermediateField.inclusion incl (α j)) i)
    (v₀ : Place F) (q : SmoothPlaneQuery p cap m) (ans : AllowedAnswers SamplingAndCoins) :
    letI : Algebra F L := (IntermediateField.inclusion incl).toRingHom.toAlgebra
    finrank F L ≤ cap →
    (smoothTowerBody (α := α) T V E D₀ one oneChild q).Sure
      (ans.add (smoothPlaneCorrect α)) (smoothPlaneCorrect β q) := by
  classical
  intro edge
  let : Algebra F L := (IntermediateField.inclusion incl).toRingHom.toAlgebra
  let out := smoothTowerInput T V E one oneChild q.1.1 q.1.2
  have rank := (smoothTowerInput_spec incl hT hV hE BA bA BB bB one hOne oneChild hChild q.1.1 q.2.1 q.1.2).1
  have rpos : 0 < out.1 := rank ▸ finrank_pos
  have ok : ParOk (primePowerCalibration cap p (n+1), 2*out.1, 1) :=
    ⟨primePowerCalibration_pos (NeZero.pos p) (Nat.succ_pos n), (Nat.mul_le_mul_left 2 (Nat.succ_le_of_lt rpos)), by norm_num, le_rfl⟩
  let Θ := primePowerCallTheta cap p (n+1) (2*out.1) 1
  have quality : primePowerTowerQuality p cap ≤ Θ :=
    primePowerTowerQuality_le_callTheta (NeZero.pos p) (Nat.succ_pos n) ok
  have one_le : (1 : ℚ) ≤ primePowerTowerQuality p cap := by
    exact_mod_cast (Nat.succ_le_of_lt (NeZero.pos p)).trans (primePowerTowerQuality_ge p cap)
  let allowed := smoothPlaneAllowed (p := p) (cap := cap) α (primePowerCallTheta_pow ok)
  have sound := smoothTowerStep_abides hz hp incl BA bA BB bB short degree bounded D₀ cols one hOne
    oneChild hChild hT hV hE v₀ q.1.1 q.2.1 q.1.2 ok edge one_le (by exact_mod_cast quality)
    (.on allowed) 0
    (fun t μ law => smoothPlaneAllowed_failure α (primePowerCallTheta_pow ok) t μ law)
    (by norm_num) (ans.add allowed)
  unfold smoothTowerBody
  rw [dite_eq_left (show ParOk (primePowerCalibration cap p (n+1),
    2*(smoothTowerInput T V E one oneChild q.1.1 q.1.2).1, 1) from ok)]
  exact smoothPlaneAnswer_sure α (primePowerCallTheta_pow ok) quality ans _ sound

end PrimeFiltration
