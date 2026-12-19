import PrimeFiltration.SmoothTotientRankOneStateSize
import PrimeFiltration.SmoothTotientRankOneChainFeas

namespace PrimeFiltration
open QL QL.P01 OneField Module NumberField Matrix RankOne

set_option maxHeartbeats 1800000 in
/-- End-to-end classical feasibility of the bounded chain with oracle calls,
uniformly over the presented degrees and written lines. -/
theorem smoothRankOneChain_totalFeas {Γ : Ctx} {p n J : Γ.ι → ℕ} (cs : ℕ)
    {K : Γ.ι → Type} [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    [∀ i, NeZero (p i)] [∀ i, IsCyclotomicExtension {p i} ℚ (K i)] {ζ : ∀ i, K i}
    {F : ∀ i, IntermediateField ℚ (K i)} [∀ i, IsTotallyReal (F i)]
    {θ : ∀ i, Basis (Fin (n i)) ℚ (F i)}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {x : ∀ i, WrittenLattice (n i) 1} {seed : ∀ i, (Fin (n i) → ℚ) × ℚ}
    {I : ∀ i, FractionalIdealOf (F i)}
    (hz : ∀ i, IsPrimitiveRoot (ζ i) (p i))
    (B : ∀ i, Basis (Fin (n i)) ℤ (𝓞 (F i))) (hB : ∀ i j, (B i j : F i) = θ i j)
    (short : ∀ i (v : Place (F i)) j, |v (θ i j)| ≤ (p i : ℝ))
    (hTable : ∀ i, IsMultiplicationTable (θ i) (T i)) (one : ∀ i, Fin (n i) → ℚ)
    (hOne : ∀ i, (θ i).equivFun.symm (one i) = 1)
    (hne : ∀ i, I i ≠ 0)
    (basis : ∀ i, Submodule.span ℤ (Set.range (idealVector (θ i) (x i) 0)) =
      (I i : Submodule (𝓞 (F i)) (F i)).restrictScalars ℤ)
    (hH : ∀ i (v : Place (F i)), 0 < v ((θ i).equivFun.symm ((x i).2 0 0)))
    (initial : ∀ i, PeriodPowerMajorized (θ i) (I i) ((θ i).equivFun.symm ((x i).2 0 0))
      (hH i) (2^J i) (seed i))
    (hp : Poly Γ p) (hn : PolyU Γ n) (hJ : PolyU Γ J) (hPower : PolyU Γ fun i => 2^J i)
    (hx : Poly Γ x) (hseed : Poly Γ seed)
    (hT : Poly Γ T) (ho : Poly Γ one) :
    Feas Γ (fun _ => baseAns cs) fun i => smoothRankOneChain (p i) (T i) (one i) (x i) (J i) (seed i) := by
  let wide i := n i*p i
  have hWide : Poly Γ wide := hn.toPoly.nat_mul hp
  let H i := (θ i).equivFun.symm ((x i).2 0 0)
  let quality i j a := PeriodPowerMajorized (θ i) (I i) (H i) (hH i) (2^(J i-j)) a
  let height i j state := SmoothChainHeight (p i) (wide i) (T i) (one i) (x i) (J i) (seed i) j state
  let P i j a := quality i j a ∧ height i j a
  have init (i) : P i 0 (seed i) := by
    refine ⟨?_,(initial i).2.1,le_max_left _ _,dvd_refl _,Or.inl rfl⟩
    simpa only [quality, Nat.sub_zero] using initial i
  have small : Small Γ (fun i => (Fin (n i) → ℚ) × ℚ)
      (fun i a => ∃ j ≤ J i, P i j a) :=
    (smoothRankOneChain_stateSmall hp hWide hn hJ hPower hT ho hx hseed (fun i => (initial i).2.1)).mono
      (fun _ _ ⟨j,hj,h⟩ => ⟨j,hj,h.2⟩)
  refine smoothRankOneChain_feas cs hp hn hJ hPower hT ho hx hseed P init ?_ small
  intro i j hj a ah out ho next yes
  let k := 2^(J i-(j+1))
  have exp : 2^(J i-j) = 2*k := by
    rw [show J i-j = J i-(j+1)+1 by omega, pow_succ, mul_comm]
  have before : PeriodPowerMajorized (θ i) (I i) (H i) (hH i) (2*k) a := exp ▸ ah.1
  have sem := smoothRootPowerAlg_spec (hz i) (B i) (hB i) (hTable i) (one i) (hOne i)
    (x i) (I i) (hne i) (basis i) (hH i) k a before (baseAns cs)
  obtain ⟨nextQuality,scale,_⟩ := sem.2.2 out ho next yes
  have hnz : 0 < n i := by
    have dim := Module.finrank_eq_card_basis (θ i)
    rw [Fintype.card_fin] at dim
    exact dim ▸ finrank_pos
  have hpWide : 0 < wide i := Nat.mul_pos hnz (NeZero.pos (p i))
  have ha : a.2 ≤ periodScaleCap (wide i) (n i) (seed i).2 := ah.2.2.1
  have newcap : next.2 ≤ periodScaleCap (wide i) (n i) (seed i).2 :=
    scale ▸ periodRootUpdate_le_cap (wide i) (n i) hpWide hnz before.2.1 ha
  have den : next.2.den ∣ (seed i).2.den := by
    rw [scale]
    exact (periodRootTolerance_den_dvd (wide i) (n i) a.2).trans ah.2.2.2.1
  have certificate := smoothRootPowerAlg_answer (short i) (B i) (hB i) (hTable i) (one i) (hOne i)
    (x i) (I i) (hne i) (basis i) (hH i) k a next before.2.1 (baseAns cs) (yes ▸ ho)
  refine ⟨nextQuality, nextQuality.2.1, newcap, den, Or.inr ?_⟩
  obtain ⟨y,eq,le⟩ := certificate
  refine ⟨y,eq,fun j => (le j).trans ?_⟩
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Rat.cast_le.2 newcap) (Rat.cast_nonneg.2 (by unfold periodCoeffBound; positivity)))
    (Rat.cast_nonneg.2 (by unfold periodCoeffBound; positivity))

end PrimeFiltration
