import SubexponentialFiltration.ScheduledLine
import SubexponentialFiltration.FullPlaneCalibration
import SubexponentialFiltration.WrittenResidueInput
import PrimeFiltration.SmoothTotientSplitBound
import PrimeFiltration.SmoothTotientInputSize

namespace SubexponentialFiltration

open QL QL.P01 QL.RankTwo PrimeFiltration OneField NumberField Matrix Module
open scoped ENNReal

/-- The complete plane reply on a scheduler query, with one bounded
attempt and an explicit failure option. -/
noncomputable def fullPlaneAttempt [Part3.Apps] [Pow2Rule] {N₀ n : ℕ}
    (m k : ℕ) [NeZero m] (C : Matrix (Fin N₀) (Fin (n+1)) ℤ)
    (T : Fin (n+1) → Fin (n+1) → Fin (n+1) → ℚ) (one : Fin (n+1) → ℚ)
    (w : WrittenShearQuery (n+1)) : Alg SamplingAndCoins (Option (WrittenPlaneReply (n+1))) :=
  let p := leastCyclotomicSplitPrime m
  let _prime : Fact p.Prime := ⟨(leastCyclotomicSplitPrime_spec m).1⟩
  let D := C.map (Int.castRingHom ℚ)
  let c := writtenAmbientColumns C
  let unit := writtenUnitCoordinates T
  scheduledPlaneOrLine m.totient m k D T one w (scheduledLine m.totient m k p D c unit T one w)

/-- Only certified values are returned. The scheduler's external clock
can stop this Las Vegas wrapper without returning an unchecked reply. -/
noncomputable def fullPlaneReply [Part3.Apps] [Pow2Rule] {N₀ n : ℕ}
    (m k : ℕ) [NeZero m] (C : Matrix (Fin N₀) (Fin (n+1)) ℤ)
    (T : Fin (n+1) → Fin (n+1) → Fin (n+1) → ℚ) (one : Fin (n+1) → ℚ)
    (w : WrittenShearQuery (n+1)) : Alg SamplingAndCoins (WrittenPlaneReply (n+1)) :=
  Alg.retry (fullPlaneAttempt m k C T one w)

set_option maxHeartbeats 4200000 in
theorem fullPlaneAttempt_spec [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound] [SphereFacts]
    {m n k Θ : ℕ} [NeZero m] (mLarge : 3 ≤ m) (hn : n+1 ≤ m.totient)
    {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {m} ℚ K]
    {ζ : K} {F : IntermediateField ℚ K} [IsTotallyReal F]
    {θ : Basis (Fin (n+1)) ℚ F} {T : Fin (n+1) → Fin (n+1) → Fin (n+1) → ℚ}
    (root : IsPrimitiveRoot ζ m) (B : Basis (Fin (n+1)) ℤ (𝓞 F)) (hB : ∀ i, (B i : F) = θ i)
    (C : Matrix (Fin (root.powerBasis ℚ).dim) (Fin (n+1)) ℤ)
    (cols : ∀ j, (∑ i, (C i j : K)*ζ^i.val) = ((B j : F) : K))
    (short : ∀ (v : Place F) i, |v (B i : F)| ≤ m)
    (hT : IsMultiplicationTable θ T) (one : Fin (n+1) → ℚ) (hOne : θ.equivFun.symm one = 1)
    (v₀ : Place F) (pol : IsPow2 (Θ : ℚ)) (t : Fin (n+1) → ℚ) :
    let w := writtenImprovementPlaneQuery Θ t
    let run := fullPlaneAttempt m k C T one w
    let quality := (primePowerTowerQuality m (schedulerCap fullPlaneExponent m) : ℚ)
    run.Sure ⊤ (fun o => ∀ a ∈ o, WrittenPlaneReply.Correct θ Θ pol quality t a) ∧
      run.prob gauss (· = none) ≤ 1/8 := by
  classical
  intro w run quality
  let p := leastCyclotomicSplitPrime m
  obtain ⟨prime,split⟩ := leastCyclotomicSplitPrime_spec m
  have pPrime : Fact p.Prime := ⟨prime⟩
  have hp : ¬ p ∣ m := by
    intro divides
    have dv := divides.trans split
    have lt : p-1 < p := Nat.sub_lt prime.pos (by decide)
    exact (not_le_of_gt lt) (Nat.le_of_dvd (by have h := prime.two_le; omega) dv)
  let q := writtenImprovementPlaneRead θ Θ pol t
  have valid : ValidShear w := ⟨q.r_pow,q.x_pow,q.one_le_x⟩
  have w1 : 1 ≤ w.1 := by
    have h : 0 < (Θ : ℚ) := by exact_mod_cast pol.pos
    have q : 1 ≤ Θ := Nat.succ_le_of_lt (by exact_mod_cast h)
    change (1 : ℚ) ≤ (Θ : ℚ)^11
    exact one_le_pow₀ (by exact_mod_cast q)
  let D := C.map (Int.castRingHom ℚ)
  let coeffs := writtenAmbientColumns C
  let unit := writtenUnitCoordinates T
  have hD (j : Fin (n+1)) : D.col j = (root.powerBasis ℚ).basis.equivFun ((B j : F) : K) := by
    apply (root.powerBasis ℚ).basis.equivFun.symm.injective
    rw [LinearEquiv.symm_apply_apply,Basis.equivFun_symm_apply]
    simpa only [D,Matrix.col_apply,Matrix.map_apply,Int.coe_castRingHom,Int.cast_smul_eq_zsmul,
      PowerBasis.basis_eq_pow,IsPrimitiveRoot.powerBasis_gen,Algebra.smul_def,Rat.cast_intCast,map_intCast] using cols j
  have hm := conductor_le_two_totient_sq m
  have hN : 2 ≤ m.totient := Nat.le_of_dvd (Nat.totient_pos.mpr (by omega))
    (even_iff_two_dvd.mp (Nat.totient_even (by omega)))
  let line := scheduledLine m.totient m k p D coeffs unit T one w
  have lineLaw := scheduledLine_probability (k := k) hN hn hm hp split root B hB D hD short
    coeffs (writtenAmbientColumns_spec root B C cols) unit (writtenUnitCoordinates_spec hT B hB)
    hT one hOne v₀ w valid w1
  have spec := scheduledPlaneOrLine_spec (k := k) hN hn hm root B hB D hD short hT one hOne v₀
    w valid line (scheduledLine_sound _ _ _ _ _ _ _ _ _ _) lineLaw
  refine ⟨?_,spec.2⟩
  intro out trace reply mem
  have g := spec.1 out trace reply mem
  have hq : (4 : ℚ) * (scheduledPlaneFactor m.totient (n+1) m k : ℚ) ≤ quality := by
    simpa only [quality,Nat.cast_mul,Nat.cast_ofNat] using
      (Nat.cast_le (α := ℚ)).mpr (fullPlaneQuality_le_scheduler (n := n+1) (k := k) hN (Nat.totient_le m))
  apply schedulerPlaneCorrect_of_quality θ pol t hq reply
  cases reply with
  | inl H => exact (SubexponentialFiltration.planeFormAccept_iff hT one hOne B hB _ w valid H).mp g
  | inr z => exact (SubexponentialFiltration.planeLineAccept_iff hT one hOne B hB w valid z).mp g

end SubexponentialFiltration
