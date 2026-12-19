import SubexponentialFiltration.WrittenChartSystem
import SubexponentialFiltration.ResidueVandermonde

namespace SubexponentialFiltration

open NumberField

/-- The subfield inclusion remains injective on rings of integers
after reduction by a rational integer. -/
theorem ringOfIntegers_dvd_map_iff {F K : Type} [Field F] [Field K] (f : F →+* K)
    (q : ℕ) (z : 𝓞 F) :
    (∃ t : 𝓞 K, RingOfIntegers.mapRingHom f z = (q : 𝓞 K) * t) ↔
    (∃ y : 𝓞 F, z = (q : 𝓞 F) * y) := by
  constructor
  · rintro ⟨t,ht⟩
    by_cases hq : (q : F) = 0
    · have h : (q : 𝓞 K) = 0 := by
        apply RingOfIntegers.ext
        change (q : K) = 0
        simpa only [map_natCast,map_zero] using congrArg f hq
      rw [h,zero_mul] at ht
      refine ⟨0,?_⟩
      rw [mul_zero]
      apply RingOfIntegers.ext
      apply f.injective
      change f (z : F) = f 0
      rw [map_zero]
      exact congrArg (fun x : 𝓞 K => (x : K)) ht
    · let y : F := (z : F) / q
      have hqK : (q : K) ≠ 0 := by
        rw [← map_natCast f]
        exact fun eq => hq (f.injective (eq.trans (map_zero f).symm))
      have eq : f y = (t : K) := by
        change f ((z : F) / q) = _
        rw [map_div₀,map_natCast,div_eq_iff hqK,mul_comm]
        exact congrArg (fun z : 𝓞 K => (z : K)) ht
      let fZ : F →ₐ[ℤ] K := ⟨f,map_intCast f⟩
      have integral : IsIntegral ℤ y := (isIntegral_algHom_iff fZ f.injective).mp
        (show IsIntegral ℤ (f y) from eq.symm ▸ t.isIntegral_coe)
      refine ⟨⟨y,integral⟩,RingOfIntegers.ext ?_⟩
      change (z : F) = (q : F) * y
      rw [mul_comm,div_mul_cancel₀ _ hq]
  · rintro ⟨y,rfl⟩
    refine ⟨RingOfIntegers.mapRingHom f y,?_⟩
    rw [map_mul,map_natCast]

/-- Combining every ambient root evaluation detects exactly divisibility
by the rational modulus, also on a subfield. -/
theorem towerFieldResidue_intersection {p M : ℕ} [Fact p.Prime] [NeZero M]
    {K F : Type} [Field K] [Field F] [NumberField K] [NumberField F]
    [IsCyclotomicExtension {M} ℚ K] {ζ : K} (root : IsPrimitiveRoot ζ M)
    (f : F →+* K) (hp : ¬ p ∣ M) (j : ℕ)
    (a : Fin root.integralPowerBasis.dim → ℕ) (range : ∀ i, a i < p)
    (base : ∀ i, IsPrimitiveRoot (a i : ZMod p) M)
    (distinct : Function.Injective (fun i => (a i : ZMod p))) (z : 𝓞 F) :
    (∀ i, towerFieldResidue hp (range i) (base i) root f j z = 0) ↔
    (∃ y : 𝓞 F, z = (p^(j+1) : ℕ) * y) := by
  let χ i := writtenTowerHom hp (range i) (base i) root j
  have values (i : Fin root.integralPowerBasis.dim) :
      ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero j)) (ZMod p)
        (χ i root.integralPowerBasis.gen) = (a i : ZMod p) := by
    change ZMod.castHom _ (ZMod p) (writtenTowerHom hp (range i) (base i) root j _) = _
    rw [writtenTowerHom_gen,map_natCast,(writtenTowerRoot_spec hp (range i) (base i) j).2.2.1]
  exact (powerBasis_residue_intersection (Nat.succ_pos j) root.integralPowerBasis χ
    (fun _ _ eq => distinct (by simpa only [values] using eq)) (RingOfIntegers.mapRingHom f z)).trans
      (ringOfIntegers_dvd_map_iff f _ z)

end SubexponentialFiltration
