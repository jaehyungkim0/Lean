import PrimeFiltration.PrimePowerInverseEmbedding
import QL.NumberField.Place.Mean

namespace PrimeFiltration

open QL Module NumberField

variable {p a : ℕ} [hp : Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p ^ (a + 1)} ℚ K] {ζ : K}

theorem primePower_traceDual_place_le {n : ℕ}
    (root : IsPrimitiveRoot ζ (p ^ (a + 1))) (F : IntermediateField ℚ K)
    (θ : Basis (Fin n) ℚ F) (cells : Fin n → Finset (ZMod (p ^ (a + 1))))
    (pres : IsPrimePowerPeriodPresentation ζ F θ cells)
    (missing : PrimePowerMissingFibers cells) (v : Place F) (i : Fin n) :
    |v (θ.traceDual i)| ≤ 2 := by
  classical
  let m := p ^ (a + 1)
  let : NeZero m := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  have nonempty : (cells i).Nonempty := by
    by_contra h
    have he := Finset.not_nonempty_iff_eq_empty.mp h
    have hz : θ i = 0 := Subtype.ext (by simpa [he, period] using pres.1 i)
    exact θ.ne_zero i hz
  obtain ⟨x, hx⟩ := nonempty
  obtain ⟨y, same, absent⟩ := missing x
  let z := Algebra.trace F K (ζ ^ (-x).val - ζ ^ (-y).val)
  have eq : m • θ.traceDual i = z := by
    apply θ.traceDual.repr.injective
    ext j
    rw [θ.traceDual_repr_apply, θ.traceDual_repr_apply, Algebra.traceForm_apply,
      Algebra.traceForm_apply, smul_mul_assoc, map_nsmul, θ.trace_traceDual_mul]
    have tj : Algebra.trace ℚ F (z * θ j) =
        Algebra.trace ℚ K ((θ j : K) * ζ ^ (-x).val) -
        Algebra.trace ℚ K ((θ j : K) * ζ ^ (-y).val) := by
      have rel : z * θ j = Algebra.trace F K ((θ j : K) * ζ ^ (-x).val) -
          Algebra.trace F K ((θ j : K) * ζ ^ (-y).val) := by
        rw [show z * θ j = θ j • z by rw [smul_eq_mul, mul_comm],
          ← (Algebra.trace F K).map_smul, Algebra.smul_def, mul_sub, map_sub]
        rfl
      rw [rel, map_sub, Algebra.trace_trace, Algebra.trace_trace]
    rw [tj, pres.1 j]
    have tx := primePowerTrace_cells root (cells j) {x}
    have ty := primePowerTrace_cells root (cells j) {y}
    simp only [Finset.sum_singleton] at tx ty
    rw [tx, ty]
    simp only [Finset.sum_sub_distrib]
    rw [same]
    have off (j : Fin n) : (∑ u ∈ cells j, if u = y then (m : ℚ) else 0) = 0 := by
      simp [absent]
    simp only [← Nat.cast_pow]
    rw [off]
    have on : x ∈ cells j ↔ j = i := by
      refine ⟨fun h => ?_, fun h => h ▸ hx⟩
      by_contra hj
      exact Finset.disjoint_left.mp (pres.2.2 hj) h hx
    simp [on, m, nsmul_eq_mul]
  let : Algebra F ℂ := (Complex.ofRealHom.comp v).toAlgebra
  have image : ((v z : ℝ) : ℂ) =
      ∑ σ : K →ₐ[F] ℂ, σ (ζ ^ (-x).val - ζ ^ (-y).val) :=
    trace_eq_sum_embeddings ℂ (K := F) (L := K) (x := ζ ^ (-x).val - ζ ^ (-y).val)
  have hζ (σ : K →ₐ[F] ℂ) : ‖σ ζ‖ = 1 :=
    Complex.norm_eq_one_of_pow_eq_one
      (by rw [← map_pow, root.pow_eq_one, map_one]) (NeZero.ne m)
  have bound : |v z| ≤ (finrank F K : ℝ) * 2 := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, image]
    refine (norm_sum_le ..).trans ?_
    calc
      _ ≤ ∑ _σ : K →ₐ[F] ℂ, (2 : ℝ) := by
        apply Finset.sum_le_sum
        intro σ _
        rw [map_sub, map_pow, map_pow]
        exact (norm_sub_le ..).trans_eq (by simp [norm_pow, hζ]; norm_num)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, AlgHom.card, nsmul_eq_mul]
  have degree : finrank F K ≤ m := by
    have h := finrank_mul_finrank ℚ F K
    rw [IsCyclotomicExtension.Rat.finrank m K] at h
    exact (Nat.le_mul_of_pos_left _ finrank_pos).trans (h.trans_le (Nat.totient_le _))
  have zv : v z = (m : ℝ) * v (θ.traceDual i) := by
    rw [← eq, map_nsmul, nsmul_eq_mul]
  have scaled : (m : ℝ) * |v (θ.traceDual i)| = |v z| := by
    rw [zv, abs_mul, abs_of_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have h : (m : ℝ) * |v (θ.traceDual i)| ≤ (m : ℝ) * 2 := by
    rw [scaled]
    exact bound.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast degree) (by norm_num))
  exact le_of_mul_le_mul_left h (by exact_mod_cast (NeZero.pos m))

end PrimeFiltration
