import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.Data.ZMod.Basic

namespace SubexponentialFiltration

open NumberField

local instance {F : Type} [Field F] [NumberField F] : Infinite (𝓞 F) :=
  Infinite.of_injective (Int.castRingHom (𝓞 F)) Int.cast_injective

private theorem reduction_surjective {A : Type} [CommRing A] {q : ℕ} [NeZero q]
    (f : A →+* ZMod q) : Function.Surjective f := fun x =>
  ⟨(x.val : A), by rw [map_natCast, ZMod.natCast_zmod_val]⟩

theorem residueKernel_norm {F : Type} [Field F] [NumberField F] {q : ℕ} [NeZero q]
    (f : 𝓞 F →+* ZMod q) : Ideal.absNorm (RingHom.ker f) = q := by
  rw [Ideal.absNorm_apply, Submodule.cardQuot]
  exact (Nat.card_congr (f.quotientKerEquivOfSurjective (reduction_surjective f)).toEquiv).trans (Nat.card_eq_fintype_card.trans (ZMod.card q))

/-- A compatible lifted residue map has kernel equal to the corresponding
power of the original prime ideal. The inclusion follows by reducing
modulo the rational prime, and the indices agree by surjectivity. -/
theorem residueKernel_pow {F : Type} [Field F] [NumberField F]
    {p e : ℕ} [NeZero p] [NeZero (p^e)] (he : 0 < e)
    (f : 𝓞 F →+* ZMod p) (g : 𝓞 F →+* ZMod (p^e))
    (agree : (ZMod.castHom (dvd_pow_self p he.ne') (ZMod p)).comp g = f) :
    RingHom.ker g = (RingHom.ker f)^e := by
  let J : Ideal (ZMod (p^e)) := Ideal.span {(p : ZMod (p^e))}
  have member (x : 𝓞 F) (h : x ∈ RingHom.ker f) : g x ∈ J := by
    have hzero : f x = 0 := h
    have hcast := DFunLike.congr_fun agree x
    change ZMod.castHom (dvd_pow_self p he.ne') (ZMod p) (g x) = f x at hcast
    rw [← ZMod.natCast_zmod_val (g x), map_natCast, hzero] at hcast
    have dvd : p ∣ (g x).val := (ZMod.natCast_eq_zero_iff _ _).mp hcast
    obtain ⟨y,hy⟩ := dvd
    rw [← ZMod.natCast_zmod_val (g x),hy,Nat.cast_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))
  have powerZero : J^e = ⊥ := by
    change (Ideal.span {(p : ZMod (p^e))})^e = ⊥
    rw [Ideal.span_singleton_pow, ← Nat.cast_pow, ZMod.natCast_self, Ideal.span_singleton_zero]
  have inclusion : (RingHom.ker f)^e ≤ RingHom.ker g := calc
    _ ≤ (J.comap g)^e := pow_le_pow_left' member _
    _ ≤ (J^e).comap g := Ideal.le_comap_pow (f := g) (K := J) e
    _ = _ := by rw [powerZero,← RingHom.ker_eq_comap_bot]
  have normSmall : Ideal.absNorm ((RingHom.ker f)^e) = p^e := by rw [map_pow,residueKernel_norm]
  have normLarge := residueKernel_norm g
  have idx := AddSubgroup.relIndex_mul_index (H := ((RingHom.ker f)^e).toAddSubgroup)
    (K := (RingHom.ker g).toAddSubgroup) inclusion
  rw [← Ideal.absNorm_eq_index,← Ideal.absNorm_eq_index,normSmall,normLarge] at idx
  have r : ((RingHom.ker f)^e).toAddSubgroup.relIndex (RingHom.ker g).toAddSubgroup = 1 :=
    Nat.eq_of_mul_eq_mul_right (NeZero.pos (p^e)) (idx.trans (one_mul _).symm)
  exact le_antisymm (AddSubgroup.relIndex_eq_one.mp r) inclusion

end SubexponentialFiltration
