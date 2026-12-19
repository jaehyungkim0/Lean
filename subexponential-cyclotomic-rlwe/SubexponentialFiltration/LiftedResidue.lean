import SubexponentialFiltration.HenselRoot
import PrimeFiltration.SmoothTotientResidue

namespace SubexponentialFiltration

open Polynomial NumberField

/-- Every nonzero residue modulo the prime lifts to a unit at a
positive prime-power modulus. -/
theorem zmod_unit_of_reduction_ne_zero {p e : ℕ} [NeZero (p^e)] [Fact p.Prime]
    (he : 0 < e) {x : ZMod (p^e)}
    (h : ZMod.castHom (dvd_pow_self p he.ne') (ZMod p) x ≠ 0) : IsUnit x := by
  rw [← ZMod.natCast_zmod_val x, map_natCast] at h
  rw [← ZMod.natCast_zmod_val x]
  exact (ZMod.isUnit_natCast_iff_not_dvd_pow Fact.out he).2
    (fun h' => h ((ZMod.natCast_eq_zero_iff x.val p).2 h'))

/-- The polynomial vanishes at a Hensel lift of a primitive residue root,
even though the target ring is not a field. All proper-divisor factors
of the root-of-unity equation are units at the lift. -/
theorem cyclotomic_eval_primePower {M p e : ℕ} [NeZero M] [NeZero (p^e)] [Fact p.Prime]
    (he : 0 < e) (hp : ¬p ∣ M) {α : ZMod (p^e)}
    (baseRoot : IsPrimitiveRoot (ZMod.castHom (dvd_pow_self p he.ne') (ZMod p) α) M)
    (liftRoot : α^M = 1) :
    (cyclotomic M (ZMod (p^e))).eval α = 0 := by
  let τ := ZMod.castHom (dvd_pow_self p he.ne') (ZMod p)
  let q (d : ℕ) := (cyclotomic d (ZMod (p^e))).eval α
  have factors (j : ℕ) (hj : j ∈ M.properDivisors) : IsUnit (q j) := by
    have jlt := (Nat.mem_properDivisors.mp hj).2
    have dvd := (Nat.mem_properDivisors.mp hj).1
    have jp := Nat.pos_of_mem_properDivisors hj
    have ne : ¬p ∣ j := fun h => hp (h.trans dvd)
    let : NeZero (j : ZMod p) := ⟨fun h => ne ((ZMod.natCast_eq_zero_iff j p).mp h)⟩
    apply zmod_unit_of_reduction_ne_zero he
    intro hz
    have rz : IsRoot (cyclotomic j (ZMod p)) (τ α) := by
      change _ = 0
      rw [← map_cyclotomic j τ,eval_map_apply]
      exact hz
    have root := isRoot_cyclotomic_iff.mp rz
    exact (baseRoot.pow_ne_one_of_pos_of_lt jp.ne' jlt) root.pow_eq_one
  have product_unit (s : Finset ℕ) (h : ∀ j ∈ s, IsUnit (q j)) : IsUnit (∏ j ∈ s, q j) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      rw [Finset.prod_insert hj]
      exact (h j (Finset.mem_insert_self _ _)).mul (ih fun k hk => h k (Finset.mem_insert_of_mem hk))
  have u : IsUnit (∏ d ∈ M.properDivisors, q d) := product_unit _ factors
  have polynomial := prod_cyclotomic_eq_X_pow_sub_one (NeZero.pos M) (ZMod (p^e))
  rw [← Nat.cons_self_properDivisors (NeZero.ne M),Finset.prod_cons] at polynomial
  have v := congrArg (fun f => Polynomial.eval α f) polynomial
  change evalRingHom α _ = evalRingHom α _ at v
  rw [map_mul,map_prod,map_sub,map_pow,map_one] at v
  change q M * (∏ d ∈ M.properDivisors, q d) = (eval α X)^M-1 at v
  rw [eval_X,liftRoot,sub_self] at v
  change q M * (∏ d ∈ M.properDivisors, q d) = 0 at v
  exact u.mul_right_cancel (v.trans (zero_mul _).symm)

/-- The ambient cyclotomic power basis gives an actual residue homomorphism
at the lifted root. Evaluation of its integer coordinates is the same
written program used for the first residue digit. -/
noncomputable def liftedResidueHom {M p e : ℕ} [NeZero M] [NeZero (p^e)] [Fact p.Prime]
    {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {M} ℚ K]
    {ζ : K} (root : IsPrimitiveRoot ζ M)
    (he : 0 < e) (hp : ¬p ∣ M) {α : ZMod (p^e)}
    (baseRoot : IsPrimitiveRoot (ZMod.castHom (dvd_pow_self p he.ne') (ZMod p) α) M)
    (liftRoot : α^M = 1) : 𝓞 K →ₐ[ℤ] ZMod (p^e) :=
  root.integralPowerBasis.lift α (by
    rw [root.integralPowerBasis_gen,
      ← minpoly.algHom_eq (IsScalarTower.toAlgHom ℤ (𝓞 K) K) Subtype.val_injective root.toInteger]
    change aeval α (minpoly ℤ ζ) = 0
    rw [← cyclotomic_eq_minpoly root (NeZero.pos M), ← eval_map_algebraMap, map_cyclotomic]
    exact cyclotomic_eval_primePower he hp baseRoot liftRoot)

theorem liftedResidueHom_root {M p e : ℕ} [NeZero M] [NeZero (p^e)] [Fact p.Prime]
    {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {M} ℚ K]
    {ζ : K} (root : IsPrimitiveRoot ζ M)
    (he : 0 < e) (hp : ¬p ∣ M) {α : ZMod (p^e)}
    (baseRoot : IsPrimitiveRoot (ZMod.castHom (dvd_pow_self p he.ne') (ZMod p) α) M)
    (liftRoot : α^M = 1) :
    liftedResidueHom root he hp baseRoot liftRoot root.toInteger = α := by
  rw [← root.integralPowerBasis_gen]
  unfold liftedResidueHom
  apply PowerBasis.lift_gen

end SubexponentialFiltration
