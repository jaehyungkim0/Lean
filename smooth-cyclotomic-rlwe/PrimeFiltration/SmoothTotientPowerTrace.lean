import PrimeFiltration.SmoothTotientResidueSearch
import QL.Data.Number.Gcd

namespace PrimeFiltration

open QL NumberField Module

/-- Sum all conjugates in a split residue field and recover an integer by
centered lifting. The bound on the modulus is proved in the correctness theorem. -/
def splitPowerTrace (m p : ℕ) [NeZero m] (a : ZMod p) (t : ℕ) : ℤ :=
  (∑ j : ZMod m, if j.val.Coprime m then a^(j.val*t) else 0).valMinAbs

attribute [local instance] enumZMod

theorem splitPowerTrace_poly {Γ : Ctx} {m p t : Γ.ι → ℕ} [∀ i, NeZero (m i)]
    [∀ i, NeZero (p i)] {a : ∀ i, ZMod (p i)} (hm : PolyU Γ m) (hp : Poly Γ p)
    (ha : Poly Γ a) (ht : Poly Γ t) :
    Poly Γ fun i => splitPowerTrace (m i) (p i) (a i) (t i) := by
  unfold splitPowerTrace
  apply Poly.zmod_valMinAbs
  apply Poly.finset_sum hp.zmod_one (Poly.finset_univ (polyEnum_zmod hm))
  apply Poly.ite' (Poly.var.zmod_val.nat_coprime hm.toPoly.weaken)
    (ha.weaken.zmod_pow' (Poly.var.zmod_val.nat_mul ht.weaken)) hp.weaken.zmod_zero

theorem splitPowerTrace_correct {m p : ℕ} [NeZero m] [hp : Fact p.Prime]
    {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {m} ℚ K]
    {ζ : K} (root : IsPrimitiveRoot ζ m) (split : m ∣ p-1)
    {a : ZMod p} (prim : IsPrimitiveRoot a m) (wide : 2*m < p) (t : ℕ) :
    (splitPowerTrace m p a t : ℚ) = Algebra.trace ℚ K (ζ^t) := by
  classical
  let := IsCyclotomicExtension.isGalois {m} ℚ K
  have int : IsIntegral ℤ (Algebra.trace ℚ K (ζ^t)) := Algebra.isIntegral_trace ((root.isIntegral (NeZero.pos m)).pow t)
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp int
  change (z : ℚ) = Algebra.trace ℚ K (ζ^t) at hz
  let u := root.toInteger
  have integral : (z : 𝓞 K) = ∑ v : (ZMod m)ˣ, u^((v : ZMod m).val*t) := by
    apply Subtype.ext
    change (z : K) = algebraMap (𝓞 K) K (∑ _, _)
    rw [map_sum]
    have e := congrArg (algebraMap ℚ K) hz
    rw [map_intCast, trace_eq_sum_automorphisms] at e
    rw [e, ← (IsCyclotomicExtension.Rat.galEquivZMod m K).toEquiv.sum_comp]
    apply Finset.sum_congr rfl
    intro v _
    simp only [map_pow, IsCyclotomicExtension.Rat.galEquivZMod_apply_of_pow_eq m K v root.pow_eq_one,
      pow_mul]
    rfl
  have res := congrArg (splitResidueHom root split prim) integral
  simp only [map_intCast, map_sum, map_pow, u, splitResidueHom_root] at res
  let f (j : ZMod m) := a^(j.val*t)
  have allUnits : (∑ v : (ZMod m)ˣ, f v) = ∑ j : ZMod m, if j.val.Coprime m then f j else 0 := by
    rw [← Finset.sum_filter]
    let e := ZMod.unitsEquivCoprime (n := m)
    calc
      _ = ∑ j : {j : ZMod m // j.val.Coprime m}, f j.val :=
        e.sum_comp (fun j => f j.val)
      _ = _ := (Finset.sum_subtype _ (by simp) f).symm
  have bound : |(z : ℝ)| ≤ m := by
    have eq := congrArg (algebraMap ℚ ℂ) hz
    rw [map_intCast, trace_eq_sum_embeddings ℂ] at eq
    calc
      _ = ‖(z : ℂ)‖ := by simp
      _ ≤ ∑ σ : K →ₐ[ℚ] ℂ, ‖σ (ζ^t)‖ := eq ▸ norm_sum_le _ _
      _ = finrank ℚ K := by
        have term (σ : K →ₐ[ℚ] ℂ) : ‖σ (ζ^t)‖ = 1 := by
          have h : ‖σ ζ‖ ^ m = 1 := by rw [← norm_pow, ← map_pow, root.pow_eq_one, map_one, norm_one]
          have one := (pow_left_inj₀ (norm_nonneg _) (zero_le_one (α := ℝ)) (NeZero.ne m)).mp
            (h.trans (one_pow m).symm)
          simp [map_pow, norm_pow, one]
        simp only [term, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, AlgHom.card]
      _ ≤ m := by exact_mod_cast (IsCyclotomicExtension.Rat.finrank m K ▸ Nat.totient_le m)
  have boundZ : |z| ≤ (m : ℤ) := by exact_mod_cast bound
  have wideZ : 2*(m : ℤ) < p := by exact_mod_cast wide
  rw [← hz]
  apply congrArg (Int.cast : ℤ → ℚ)
  apply (ZMod.valMinAbs_spec _ _).mpr
  exact ⟨allUnits.symm.trans res.symm, by obtain ⟨_,_⟩ := abs_le.mp boundZ; constructor <;> linarith⟩

/-- The modulus for exact trace recovery splits at conductor 2m, so it is
strictly larger than twice the number of summands. -/
def ambientTracePrime (m : ℕ) [NeZero m] := leastCyclotomicSplitPrime (2*m)

instance (m : ℕ) [NeZero m] : Fact (ambientTracePrime m).Prime :=
  ⟨(leastCyclotomicSplitPrime_spec (2*m)).1⟩

theorem ambientTracePrime_spec (m : ℕ) [NeZero m] :
    m ∣ ambientTracePrime m - 1 ∧ 2*m < ambientTracePrime m := by
  obtain ⟨prime, split⟩ := leastCyclotomicSplitPrime_spec (2*m)
  have pos := prime.one_lt
  have le := Nat.le_of_dvd (by omega : 0 < leastCyclotomicSplitPrime (2*m)-1) split
  exact ⟨(dvd_mul_left m 2).trans split, by unfold ambientTracePrime; omega⟩

def ambientPowerTrace (m t : ℕ) [NeZero m] : ℚ :=
  let p := ambientTracePrime m
  let a := (splitRootSearch m p).getD 0
  (splitPowerTrace m p (a : ZMod p) t : ℚ)

theorem ambientPowerTrace_correct {m : ℕ} [NeZero m]
    {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {m} ℚ K]
    {ζ : K} (root : IsPrimitiveRoot ζ m) (t : ℕ) :
    ambientPowerTrace m t = Algebra.trace ℚ K (ζ^t) := by
  obtain ⟨split,wide⟩ := ambientTracePrime_spec m
  obtain ⟨a,_,found,prim⟩ := splitRootSearch_spec split
  simp only [ambientPowerTrace,found,Option.getD_some]
  exact splitPowerTrace_correct root split prim wide t

theorem ambientPowerTrace_poly {Γ : Ctx} {m t : Γ.ι → ℕ} [∀ i, NeZero (m i)]
    (hm : PolyU Γ m) (ht : Poly Γ t) : Poly Γ fun i => ambientPowerTrace (m i) (t i) := by
  have twice := (Poly.un_const 2).un_mul hm
  have large (i : Γ.ι) : 2 ≤ 2*m i := by have := NeZero.pos (m i); omega
  obtain ⟨d, bound⟩ := cyclotomic_splitPrime_polynomial
  have hp : PolyU Γ fun i => ambientTracePrime (m i) := PolyU.of_bd
    (cyclotomic_splitPrime_poly twice large) ((twice.un_pow d).bd.of_le fun i => bound _ (large i))
  have root := (splitRootSearch_poly hm hp (fun i => (Fact.out : (ambientTracePrime (m i)).Prime).ne_zero)).option_getD
    (QL.Poly.const 0)
  exact (splitPowerTrace_poly hm hp.toPoly (hp.toPoly.zmod_natCast root) ht).rat_intCast

end PrimeFiltration
