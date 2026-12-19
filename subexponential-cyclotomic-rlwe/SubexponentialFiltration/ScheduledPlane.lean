import SubexponentialFiltration.BinaryEvents
import SubexponentialFiltration.WeakQualitySchedule
import SubexponentialFiltration.SeedEvents

namespace SubexponentialFiltration

open QL QL.P01 PrimeFiltration OneField Matrix Module NumberField
open scoped ENNReal

noncomputable def weakGainExponent : ℕ := Classical.choose uniformImprovement_arithmetic

theorem weakGainExponent_pos : 1 ≤ weakGainExponent :=
  (Classical.choose_spec uniformImprovement_arithmetic).1

/-- Explicit finite recursion for a plane with a promised line cutoff.
The output is measured using `scheduledPlaneFactor`. -/
noncomputable def scheduledPlane [Part3.Apps] [Pow2Rule] {n N₀ : ℕ}
    (N m k : ℕ) [NeZero m] (D₀ : Matrix (Fin N₀) (Fin (n+1)) ℚ)
    (T : Fin (n+1) → Fin (n+1) → Fin (n+1) → ℚ) (one : Fin (n+1) → ℚ)
    (q : GeneralPlaneRequest (n+1)) :=
  let d := weakGainExponent
  weakPlaneRun m k (gainLastIndex N d) (gainDyadicBase N^d) (weakQualityAt N (n+1) m k)
    D₀ T one (weakQualityDepth N (n+1) m k d) q

noncomputable def scheduledPlaneFactor (N n m k : ℕ) :=
  weakQualityAt N n m k (weakQualityDepth N n m k weakGainExponent)

theorem scheduledPlaneFactor_bound {N n m k : ℕ} (hN : 2 ≤ N) :
    scheduledPlaneFactor N n m k ≤ (gainDyadicBase N^weakGainExponent)^4 :=
  (weakQualityDepth_bounds (n := n) (m := m) (k := k) hN weakGainExponent_pos).2.2.2.1

theorem weakQualityAt_pow (N n m k j : ℕ) : IsPow2 (weakQualityAt N n m k j : ℚ) := by
  unfold weakQualityAt
  let z := seedExponent n m k - j*(Nat.clog 2 (2*N)-1)
  refine ⟨(z : ℤ),?_⟩
  change ((2^z : ℕ) : ℝ) = (2 : ℝ)^(z : ℤ)
  norm_num [zpow_natCast]

theorem scheduledPlaneFactor_pow (N n m k : ℕ) : IsPow2 (scheduledPlaneFactor N n m k : ℚ) :=
  weakQualityAt_pow N n m k _

theorem scheduledPlane_sound [Part3.Apps] [Pow2Rule] {n N₀ : ℕ}
    (N m k : ℕ) [NeZero m] (D₀ : Matrix (Fin N₀) (Fin (n+1)) ℚ)
    (T : Fin (n+1) → Fin (n+1) → Fin (n+1) → ℚ) (one : Fin (n+1) → ℚ)
    (q : GeneralPlaneRequest (n+1)) :
    (scheduledPlane N m k D₀ T one q).Sure ⊤
      (fun out => ∀ H ∈ out, generalFormAccept T q.1 (scheduledPlaneFactor N (n+1) m k : ℚ) q.2 H) :=
  weakPlaneRun_sound m k _ _ _ D₀ T one _ q

set_option maxHeartbeats 2700000 in
theorem scheduledPlane_probability [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound] [SphereFacts]
    {N n m k : ℕ} [NeZero m] (hN : 2 ≤ N) (hn : n+1 ≤ N) (hm : m ≤ 2*N^2)
    {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {m} ℚ K]
    {ζ : K} {F : IntermediateField ℚ K} [IsTotallyReal F]
    {θ : Basis (Fin (n+1)) ℚ F} {T : Fin (n+1) → Fin (n+1) → Fin (n+1) → ℚ}
    (root : IsPrimitiveRoot ζ m) (B : Basis (Fin (n+1)) ℤ (𝓞 F)) (hB : ∀ i, (B i : F) = θ i)
    (D₀ : Matrix (Fin (root.powerBasis ℚ).dim) (Fin (n+1)) ℚ)
    (cols : ∀ i, D₀.col i = (root.powerBasis ℚ).basis.equivFun ((B i : F) : K))
    (short : ∀ (v : Place F) i, |v (B i : F)| ≤ m)
    (hT : IsMultiplicationTable θ T) (one : Fin (n+1) → ℚ) (hOne : θ.equivFun.symm one = 1)
    (v₀ : Place F)
    (U : LatData F (Fin 2)) (x : WrittenLattice (n+1) 2) (hx : IsEncodingOf θ x U.lat)
    {X : ℚ} (hX : 1 ≤ X) (degree : U.lat.deg ≤ 0)
    (promise : ∀ W : U.lat.Saturated, moduleRank W.1 = 1 → U.lat.metric.degree W.1 ≤ Real.log X/2) :
    (scheduledPlane N m k D₀ T one (x,X)).prob gauss (· = none) ≤ 1/8 := by
  let d := weakGainExponent
  let b := gainDyadicBase N
  let R := b^d
  let J := gainLastIndex N d
  let A := weakQualityAt N (n+1) m k
  let depth := weakQualityDepth N (n+1) m k d
  obtain ⟨hJ,hR,dim,_,sizing⟩ := weakQualityDepth_bounds (n := n+1) (m := m) (k := k) hN weakGainExponent_pos
  have pow j (_ : j < depth) : IsPow2 (A j : ℚ) := weakQualityAt_pow N (n+1) m k j
  have gain (j : ℕ) (hj : j < depth) (Y : ℚ) (hY : 1 ≤ Y) :
      let P := stageCalibration m (n+1) J (determinantAmplitude (n+1) m)
      let Z := gainRoot P (A j) R
      descentTarget P 18 1 (Y*Z)/2+10/9 ≤ (A (j+1) : ℚ)*Y := by
    have improve := (Classical.choose_spec uniformImprovement_arithmetic).2 (A := A j) hN hn hm
    have cap := improve.2.2 hY (sizing j hj).1
    have eq : 2*(A j : ℚ) = (b : ℚ)*A (j+1) := by exact_mod_cast (sizing j hj).2
    have pos : (b : ℚ) ≠ 0 := by dsimp [b,gainDyadicBase]; positivity
    refine cap.trans_eq ?_
    rw [eq,mul_comm (b : ℚ),mul_div_cancel_right₀ _ pos]
  exact weakPlaneRun_probability root B hB D₀ cols short hT one hOne v₀ hJ hR dim A
    (weakQualityAt_initial N (n+1) m k) (fun j hj => (sizing j hj).1) pow gain
    (fun q => classicalPlaneSeed_events m k 6 T one _ q)
    (weakPlaneBody_events m J R A D₀ T one) U x hx hX degree promise

noncomputable def scheduledPlaneEvents (N n m k : ℕ) : ℕ :=
  (3*splitProductEvents n m 6+1) *
    (2*planeBodyEvents n m (gainLastIndex N weakGainExponent)+2)^
      weakQualityDepth N n m k weakGainExponent

theorem scheduledPlane_events [Part3.Apps] [Pow2Rule] {n N₀ : ℕ}
    (N m k : ℕ) [NeZero m] (D₀ : Matrix (Fin N₀) (Fin (n+1)) ℚ)
    (T : Fin (n+1) → Fin (n+1) → Fin (n+1) → ℚ) (one : Fin (n+1) → ℚ)
    (q : GeneralPlaneRequest (n+1)) :
    (scheduledPlane N m k D₀ T one q).events (.on ⊤) ≤ (scheduledPlaneEvents N (n+1) m k : ℝ≥0∞) :=
  closePlaneCalls_events _ _ (classicalPlaneSeed_events m k 6 T one _)
    (weakPlaneBody_events m _ _ _ D₀ T one) _ q

end SubexponentialFiltration
