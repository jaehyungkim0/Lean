import SubexponentialFiltration.WeakTowerReset
import SubexponentialFiltration.ThriftyCost

namespace SubexponentialFiltration

open QL QL.P01 PrimeFiltration OneField
open scoped ENNReal

theorem weakTowerLength_le (o : SmoothTowerOrigin) {j X : ℕ}
    (q : WeakTowerQuery j) (source : q.1.1 = o) (small : leafCount q.1.2.2 ≤ X) :
    weakTowerLength j q ≤ leafCount o + (2*weakInstanceDepth o+3) + X := by
  have p := q.2.1.1
  have depth : q.1.2.1 ≤ weakInstanceDepth o := source ▸ p
  have level := leafCount_nat_le_of_le (depth.trans Nat.lt_two_pow_self.le)
  unfold weakTowerLength
  rw [leafCount_sigma, leafCount_prod, congrArg (fun y : SmoothTowerOrigin => leafCount y) source]
  omega

/-- The ceiling for local work pays the block term once as a
polynomial factor. The tower composes this ceiling additively. -/
noncomputable def weakTowerLocalCeiling (o : SmoothTowerOrigin) (X : ℕ) :=
  leafCount o + (2*weakInstanceDepth o+3) + X + 2^(weakInstanceBlock o+1) + 3

theorem weakTowerHost_exists (cs : ℕ) :
    ∃ᵈ R : BinaryTree, ∃ e : ℕ, ∀ (o : SmoothTowerOrigin) (X : ℕ),
      (∀ r, IsFreeTowerPlane o r → leafCount r ≤ X) →
      ∀ j (q : WeakTowerQuery j), q.1.1 = o → leafCount q.1.2.2 ≤ X →
      Thrifty (baseAns cs) R (InterfaceCode.q (S := weakTowerSig j) q)
        (weakTowerProgram.run j q) ((j+1)*(weakTowerLocalCeiling o X)^e) := by
  obtain ⟨R,⟨_,Z₀,_,hZ₀,base⟩,Zs⟩ := weakTowerCompiled_exists cs
  obtain ⟨_,Z₁,_,hZ₁,step⟩ := Zs
  obtain ⟨a,_,h₀⟩ := hZ₀.exists_le_base 0
  obtain ⟨b,_,h₁⟩ := hZ₁.exists_le_base 0
  refine ⟨R,max a b,fun o X reset => ?_⟩
  let D := weakTowerLocalCeiling o X
  have large : 3 ≤ D := Nat.le_add_left _ _
  have pos : 0 < D := by omega
  refine weakTower_fixedOriginThrifty cs R o (D^max a b) X reset ?_ ?_
  · intro q src len
    have z : weakTowerWork 0 q < D := by
      have h := weakTowerLength_le o q src len
      simp only [weakTowerWork,ite_true]
      rw [src]
      unfold D weakTowerLocalCeiling
      omega
    exact (base q).2.mono ((h₀ q D large (by simpa using z)).trans
      (Nat.pow_le_pow_right pos (le_max_left ..)))
  · intro j q src len
    have z : weakTowerWork (j+1) q < D := by
      have h := weakTowerLength_le o q src len
      simp only [weakTowerWork,Nat.succ_ne_zero,ite_false,add_zero]
      refine h.trans_lt ?_
      exact (Nat.lt_add_of_pos_right (by decide : 0 < 3)).trans_le
        (Nat.add_le_add_right (Nat.le_add_right _ _) 3)
    exact (step j q).2.mono ((h₁ ⟨j,q⟩ D large (by simpa using z)).trans
      (Nat.pow_le_pow_right pos (le_max_right ..)))

end SubexponentialFiltration
