import SubexponentialFiltration.LiftedResidue
import SubexponentialFiltration.ReductionIdeal
import PrimeFiltration.SmoothTotientResidueSearch

namespace SubexponentialFiltration

open Polynomial NumberField PrimeFiltration

/-- After (j) lift steps the root is written modulo (p^(j+1)).
At each step only the new digit is searched. -/
def rootTower (p M a : ℕ) : ℕ → Option ℕ
  | 0 => some a
  | j+1 => (rootTower p M a j).bind fun x =>
    (liftRootDigit p (j+1) M x).map (fun d => x+d*p^(j+1))

theorem rootTower_spec {p M a : ℕ} [Fact p.Prime] [NeZero M]
    (hp : ¬p ∣ M) (ha : a < p) (baseRoot : IsPrimitiveRoot (a : ZMod p) M) (j : ℕ) :
    ∃ x, rootTower p M a j = some x ∧ x < p^(j+1) ∧
      (x : ZMod p) = a ∧ (p : ℤ)^(j+1) ∣ (x : ℤ)^M-1 := by
  induction j with
  | zero =>
    refine ⟨a,rfl,by simpa using ha,rfl,?_⟩
    rw [Nat.zero_add,pow_one,← ZMod.intCast_zmod_eq_zero_iff_dvd _ p,Int.cast_sub,Int.cast_pow,Int.cast_natCast,
      baseRoot.pow_eq_one,Int.cast_one,sub_self]
  | succ j ih =>
    obtain ⟨x, result, hx, modp, root⟩ := ih
    have simple : (M : ZMod p)*(x : ZMod p)^(M-1) ≠ 0 := by
      rw [modp]
      apply mul_ne_zero (fun h => hp ((ZMod.natCast_eq_zero_iff M p).mp h))
      apply pow_ne_zero
      intro bad
      have h := baseRoot.pow_eq_one
      rw [bad,zero_pow (NeZero.ne M)] at h
      exact zero_ne_one h
    obtain ⟨d, digit, hd, next⟩ := liftRootDigit_spec (by omega : 1 ≤ j+1) (NeZero.pos M) root simple
    have rep : x+d*p^(j+1) < p^(j+1+1) := by
      calc
        _ < p^(j+1)+d*p^(j+1) := Nat.add_lt_add_right hx _
        _ = (d+1)*p^(j+1) := by ring
        _ ≤ _ := by rw [pow_succ' p (j+1)]; exact Nat.mul_le_mul_right _ hd
    refine ⟨x+d*p^(j+1),by simp [rootTower,result,digit],rep,by simp [modp],?_⟩
    exact_mod_cast next

/-- The residue homomorphism supplied by the lifted root reduces to
the original split-prime map. -/
theorem liftedResidueHom_compatible {M p e : ℕ} [NeZero M] [NeZero (p^e)] [Fact p.Prime]
    {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {M} ℚ K]
    {ζ : K} (root : IsPrimitiveRoot ζ M)
    (he : 0 < e) (hp : ¬p ∣ M) {α : ZMod (p^e)}
    (baseRoot : IsPrimitiveRoot (ZMod.castHom (dvd_pow_self p he.ne') (ZMod p) α) M)
    (liftRoot : α^M = 1) (split : M ∣ p-1) :
    (ZMod.castHom (dvd_pow_self p he.ne') (ZMod p)).comp
      (liftedResidueHom root he hp baseRoot liftRoot).toRingHom =
      (splitResidueHom root split baseRoot).toRingHom := by
  let τ := ZMod.castHom (dvd_pow_self p he.ne') (ZMod p)
  let casting : ZMod (p^e) →ₐ[ℤ] ZMod p :=
    ⟨τ, fun z => by
      change τ (z : ZMod (p^e)) = (z : ZMod p)
      exact map_intCast τ z⟩
  have eq : casting.comp (liftedResidueHom root he hp baseRoot liftRoot) =
      splitResidueHom root split baseRoot := by
    apply root.integralPowerBasis.algHom_ext
    rw [root.integralPowerBasis_gen,AlgHom.comp_apply,liftedResidueHom_root,splitResidueHom_root]
    rfl
  exact congrArg AlgHom.toRingHom eq

end SubexponentialFiltration
