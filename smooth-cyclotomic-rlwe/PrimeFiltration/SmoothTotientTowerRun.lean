import PrimeFiltration.SmoothTotientTowerBody
import PrimeFiltration.SmoothTotientTowerBase

namespace PrimeFiltration

open QL QL.P01 QL.RankTwo QL.Boot QL.Approx Matrix Module NumberField OneField
open scoped MatrixOrder

variable {p cap : ℕ} [NeZero p] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {n : ℕ → ℕ}
    {F : ℕ → IntermediateField ℚ K} [∀ j, IsTotallyReal (F j)]
    {θ : ∀ j, Basis (Fin (n j + 1)) ℚ (F j)}
    [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]

/-- The exact Gauss base and the written child scheduler form a recursive
plane solver on any given tower of written field data. -/
noncomputable def smoothTowerProgram
    (T : ∀ j, Fin (n j+1) → Fin (n j+1) → Fin (n j+1) → ℚ)
    (one : ∀ j, Fin (n j+1) → ℚ)
    (E : ∀ j, Matrix (Fin (n (j+1)+1)) (Fin (n j+1)) ℚ)
    {N : ℕ} (D : ∀ j, Matrix (Fin N) (Fin (n j+1)) ℚ) :
    TowerProgram (fun j => smoothPlaneSig p cap (n j+1)) where
  bottom q := smoothTowerBase (T 0) (one 0) (writtenImprovementPlaneQuery q.1.1 q.1.2)
  body j q := smoothTowerBody (α := θ j) (T (j+1)) (T j) (E j) (D j) (one (j+1)) (one j) q

omit [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound] in
theorem smoothPlaneCorrect_relax {m Θ : ℕ} {L : IntermediateField ℚ K}
    [IsTotallyReal L] (β : Basis (Fin m) ℚ L) (pow : IsPow2 (Θ : ℚ)) (t : Fin m → ℚ)
    {s u : ℚ} (le : s ≤ u) {a : WrittenPlaneReply m} :
    WrittenPlaneReply.Correct β Θ pow s t a →
      WrittenPlaneReply.Correct β Θ pow u t a := by
  cases a with
  | inr z => exact id
  | inl H =>
    let q := writtenImprovementPlaneRead β Θ pow t
    intro h
    refine ⟨h.integral,h.lower,totLe_smul_iff.2 fun v => ?_⟩
    have scale : s*q.x ≤ u*q.x :=
      mul_le_mul_of_nonneg_right le (show 0 ≤ q.x by change (0 : ℚ) ≤ ((Θ^4 : ℕ) : ℚ); positivity)
    have widen : (↑(s*q.x) : ℝ) • q.gram.map v ≤ (↑(u*q.x) : ℝ) • q.gram.map v :=
      smul_le_smul_of_nonneg_right (Rat.cast_le.2 scale) ((totPos_gram q.r_pos q.t v).posSemidef.nonneg)
    exact (totLe_smul_iff.1 h.upper v).trans widen

set_option maxHeartbeats 3700000 in
theorem smoothTowerProgram_sure (ans : AllowedAnswers SamplingAndCoins)
    (hz : IsPrimitiveRoot ζ p) (hp : 2 < p)
    (incl : ∀ j, F j ≤ F (j+1))
    (step : ∀ j, letI : Algebra (F j) (F (j+1)) := (IntermediateField.inclusion (incl j)).toRingHom.toAlgebra
      finrank (F j) (F (j+1)) ≤ cap)
    (dim₀ : finrank ℚ (F 0) = 1)
    (basis : ∀ j, Basis (Fin (n j+1)) ℤ (𝓞 (F j)))
    (hBasis : ∀ j i, (basis j i : F j) = θ j i)
    (short : ∀ j (v : Place (F j)) i, |v (θ j i)| ≤ (p : ℝ))
    (degree : ∀ j, n j + 1 ≤ p)
    {T : ∀ j, Fin (n j+1) → Fin (n j+1) → Fin (n j+1) → ℚ}
    {one : ∀ j, Fin (n j+1) → ℚ}
    {E : ∀ j, Matrix (Fin (n (j+1)+1)) (Fin (n j+1)) ℚ}
    {D : ∀ j, Matrix (Fin (hz.powerBasis ℚ).dim) (Fin (n j+1)) ℚ}
    (cols : ∀ j i, (D j).col i = (hz.powerBasis ℚ).basis.equivFun ((basis j i : F j) : K))
    (hT : ∀ j, IsMultiplicationTable (θ j) (T j))
    (hOne : ∀ j, (θ j).equivFun.symm (one j) = 1)
    (hE : ∀ j i k, E j i k = (θ (j+1)).repr (IntermediateField.inclusion (incl j) (θ j k)) i)
    (place : ∀ j, Place (F j)) :
    ∀ j q, ((smoothTowerProgram (p := p) (cap := cap) (θ := θ) T one E D).run j q).Sure
      ans (smoothPlaneCorrect (θ j) q) := by
  apply TowerProgram.sure
  · intro q a out
    have cert := smoothTowerBase_sure (hT 0) (one 0) (hOne 0) dim₀ q.1.1 q.2.1 q.1.2
      a (out.mono (fun _ _ _ => trivial))
    have b : (6 : ℚ) ≤ primePowerTowerQuality p cap := by
      have h : 6 ≤ primePowerTowerQuality p cap := by
        unfold primePowerTowerQuality
        have h₁ : 0 < p^64 := pow_pos (NeZero.pos p) _
        have h₂ := Nat.two_pow_pos (352*cap^2)
        calc
          6 ≤ 2^224 := by decide
          _ ≤ 2^224*p^64 := Nat.le_mul_of_pos_right _ h₁
          _ ≤ _ := Nat.le_mul_of_pos_right _ h₂
      exact_mod_cast h
    exact smoothPlaneCorrect_relax (θ 0) q.2.1 q.1.2 b cert
  · intro j q
    exact smoothTowerBody_sure hz hp (incl j) (basis j) (hBasis j) (basis (j+1)) (hBasis (j+1))
      (short j) (degree j) (fun i v => short (j+1) v i) (D j) (cols j)
      (one (j+1)) (hOne (j+1)) (one j) (hOne j) (hT (j+1)) (hT j) (hE j) (place j) q ans (step j)

end PrimeFiltration
