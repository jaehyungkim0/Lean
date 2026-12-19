import SubexponentialFiltration.RootTower

namespace SubexponentialFiltration

open Polynomial NumberField PrimeFiltration

theorem rootTower_later_congr {p M a i j x y : ℕ}
    (le : i ≤ j) (first : rootTower p M a i = some x) (last : rootTower p M a j = some y) :
    (y : ZMod (p^(i+1))) = x := by
  induction j generalizing y with
  | zero =>
    have e : i = 0 := by omega
    subst i
    rw [first] at last
    rw [Option.some.inj last]
  | succ j ih =>
    by_cases eq : i = j+1
    · subst i
      rw [first] at last
      rw [Option.some.inj last]
    · cases h : rootTower p M a j with
      | none => simp [rootTower,h] at last
      | some z =>
        cases k : liftRootDigit p (j+1) M z with
        | none => simp [rootTower,h,k] at last
        | some d =>
          have ey : y = z+d*p^(j+1) := by
            have ls := last
            rw [rootTower,h] at ls
            change (liftRootDigit p (j+1) M z).map (fun d => z+d*p^(j+1)) = some y at ls
            rw [k] at ls
            exact (Option.some.inj ls).symm
          have dij : i ≤ j := by omega
          have div : p^(i+1) ∣ p^(j+1) := pow_dvd_pow p (Nat.succ_le_succ dij)
          have zero := (ZMod.natCast_eq_zero_iff (p^(j+1)) (p^(i+1))).mpr div
          rw [ey,Nat.cast_add,Nat.cast_mul,zero,mul_zero,add_zero,ih dij h]

theorem liftedResidueHom_tower_compatible {M p i j : ℕ} [NeZero M]
    [NeZero (p^i)] [NeZero (p^j)] [Fact p.Prime]
    {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {M} ℚ K]
    {ζ : K} (root : IsPrimitiveRoot ζ M) (hi : 0 < i) (hj : 0 < j) (le : i ≤ j)
    (hp : ¬p ∣ M) {a : ZMod (p^i)} {b : ZMod (p^j)}
    (baseA : IsPrimitiveRoot (ZMod.castHom (dvd_pow_self p hi.ne') (ZMod p) a) M)
    (baseB : IsPrimitiveRoot (ZMod.castHom (dvd_pow_self p hj.ne') (ZMod p) b) M)
    (aRoot : a^M = 1) (bRoot : b^M = 1)
    (eq : ZMod.castHom (pow_dvd_pow p le) (ZMod (p^i)) b = a) :
    (ZMod.castHom (pow_dvd_pow p le) (ZMod (p^i))).comp
      (liftedResidueHom root hj hp baseB bRoot).toRingHom =
      (liftedResidueHom root hi hp baseA aRoot).toRingHom := by
  let τ := ZMod.castHom (pow_dvd_pow p le) (ZMod (p^i))
  let caster : ZMod (p^j) →ₐ[ℤ] ZMod (p^i) := ⟨τ,map_intCast τ⟩
  have res : caster.comp (liftedResidueHom root hj hp baseB bRoot) =
      liftedResidueHom root hi hp baseA aRoot := by
    apply root.integralPowerBasis.algHom_ext
    rw [root.integralPowerBasis_gen,AlgHom.comp_apply,liftedResidueHom_root,liftedResidueHom_root]
    exact eq
  exact congrArg AlgHom.toRingHom res

end SubexponentialFiltration
