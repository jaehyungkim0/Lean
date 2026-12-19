import PrimeFiltration.RecoveryCertificate
import PrimeFiltration.SmoothTotientFixedTable
import PrimeFiltration.PeriodDiscriminant

namespace PrimeFiltration

open QL Matrix Module NumberField OneField
open scoped nonZeroDivisors

/-- Compute the scalar covolume squared from the integral multiplication
table using the same normalization as the written certificate. -/
def recoveryWrittenScalarCovolSq {d : ℕ} (T : Fin d → Fin d → Fin d → ℚ) : ℚ :=
  |writtenPeriodDiscriminant T| / (d : ℚ)^d

theorem recoveryWrittenScalarCovolSq_poly {Γ : Ctx} {d : Γ.ι → ℕ}
    {T : ∀ i, Fin (d i) → Fin (d i) → Fin (d i) → ℚ}
    (hd : PolyU Γ d) (hT : Poly Γ T) :
    Poly Γ fun i => recoveryWrittenScalarCovolSq (T i) :=
  (writtenPeriodDiscriminant_poly hd hT).rat_abs.rat_div (hd.toPoly.rat_natCast.rat_pow hd)

theorem recoveryWrittenScalarCovolSq_eq {F : Type} [Field F] [NumberField F] {d : ℕ}
    {B : Basis (Fin d) ℤ (𝓞 F)} {T : Fin d → Fin d → Fin d → ℚ}
    (table : IsMultiplicationTable (B.localizationLocalization ℚ (nonZeroDivisors ℤ) F) T) :
    recoveryWrittenScalarCovolSq T = recoveryScalarCovolSq F := by
  have dim : finrank ℚ F = d :=
    (finrank_eq_card_basis (B.localizationLocalization ℚ (nonZeroDivisors ℤ) F)).trans
      (Fintype.card_fin d)
  rw [recoveryWrittenScalarCovolSq, recoveryScalarCovolSq, dim,
    writtenPeriodDiscriminant_eq_of_table table B (fun _ => (Basis.localizationLocalization_apply ..).symm)]

/-- Compute the normalized trace Gram matrix from written basis entries.
The matrix `conj` is conjugation in the ambient power basis. -/
def recoveryWrittenTraceGram {n r N : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (conj : Matrix (Fin n) (Fin n) ℚ) (w : Fin r → ℚ)
    (B : Fin N → Fin r → Fin n → ℚ) : Matrix (Fin N) (Fin N) ℚ :=
  of fun i j => (∑ k, w k * writtenPeriodTrace T
    (periodProduct T (conj *ᵥ B j k) (B i k))) / n

theorem recoveryWrittenTraceGram_poly {Γ : Ctx} {n r N : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {cn : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℚ}
    {w : ∀ i, Fin (r i) → ℚ} {B : ∀ i, Fin (N i) → Fin (r i) → Fin (n i) → ℚ}
    (hn : PolyU Γ n) (hr : PolyU Γ r) (hN : PolyU Γ N)
    (hT : Poly Γ T) (hcn : Poly Γ cn) (hw : Poly Γ w) (hB : Poly Γ B) :
    Poly Γ fun i => recoveryWrittenTraceGram (T i) (cn i) (w i) (B i) := by
  let e := PolyEnum.fin hN
  apply Poly.lam e
  apply Poly.lam e.weaken
  apply Poly.rat_div _ hn.toPoly.weaken.weaken.rat_natCast
  apply Poly.finset_sum (QL.Poly.const (1 : ℚ)) (Poly.finset_univ (PolyEnum.fin hr).weaken.weaken)
  let Δ := ((Γ.all fun i => Fin (N i)).all fun p => Fin (N p.1)).all fun p => Fin (r p.1.1)
  have i : Poly Δ (fun p => p.1.1.2.1) := Poly.var.weaken.weaken
  have j : Poly Δ (fun p => p.1.2.1) := Poly.var.weaken
  have k : Poly Δ (fun p => p.2.1) := Poly.var
  have b₁ := (hB.weaken.weaken.weaken.app i).app k
  have b₂ := (hB.weaken.weaken.weaken.app j).app k
  have c := Poly.mulVec (QL.Poly.const (1 : ℚ)) hcn.weaken.weaken.weaken b₂
  have term := (hw.weaken.weaken.weaken.app k).rat_mul
    (writtenPeriodTrace_poly hT.weaken.weaken.weaken
      (periodProduct_poly hT.weaken.weaken.weaken c b₁))
  exact term.le (Ctx.Le.extMono fun _ _ _ => trivial)

section Coordinates

variable {m : ℕ} [NeZero m] {K : Type} [Field K] [NumberField K]
  [IsCyclotomicExtension {m} ℚ K] {ζ : K}

/-- The written exponent `m-1` gives complex conjugation at every
embedding, including when the field has real places. -/
theorem recoveryAmbientAction_conj (root : IsPrimitiveRoot ζ m) (v : K →+* ℂ) (x : K) :
    let b := root.powerBasis ℚ
    v (b.basis.equivFun.symm (ambientAction m b.dim (m-1) *ᵥ b.basis.equivFun x)) = star (v x) := by
  let b := root.powerBasis ℚ
  let f : K →ₗ[ℚ] ℂ := v.toRatAlgHom.toLinearMap
  let A := ambientAction m b.dim (m-1)
  let a := b.basis.equivFun.symm.toLinearMap.comp (A.mulVecLin.comp b.basis.equivFun.toLinearMap)
  have conj : v (ζ ^ (m - 1)) = star (v ζ) := by
    have one : (v ζ)^m = 1 := by rw [← map_pow, root.pow_eq_one, map_one]
    have norm := Complex.norm_eq_one_of_pow_eq_one one (NeZero.ne m)
    have ne := v.injective.ne (root.ne_zero (NeZero.ne m))
    change v (ζ ^ (m - 1)) = (starRingEnd ℂ) (v ζ)
    rw [map_pow, ← Complex.inv_eq_conj norm]
    apply mul_left_injective₀ (by simpa only [map_zero] using ne : v ζ ≠ 0)
    change (v ζ) ^ (m-1) * v ζ = (v ζ)⁻¹ * v ζ
    rw [inv_mul_cancel₀ (by simpa only [map_zero] using ne), ← pow_succ,
      Nat.sub_add_cancel (NeZero.pos m), one]
  have powers (j : Fin b.dim) : b.basis j = ζ^j.val := by
    rw [b.basis_eq_pow, show b.gen = ζ from root.powerBasis_gen ℚ]
  have eq : f.comp a = (Complex.conjAe.restrictScalars ℚ).toLinearMap.comp f := by
    apply b.basis.ext
    intro j
    change v (b.basis.equivFun.symm (A *ᵥ b.basis.equivFun (b.basis j))) = star (v (b.basis j))
    have coord : b.basis.equivFun (b.basis j) = Pi.single j 1 := by
      ext i
      rw [Basis.equivFun_self]
      by_cases h : j = i <;> simp [h, eq_comm]
    rw [coord, mulVec_single_one]
    have col : A.col j = reducedPower m b.dim ((m-1)*j.val) := rfl
    rw [col, reducedPower_correct root b.basis powers, LinearEquiv.symm_apply_apply,
      powers, pow_mul, map_pow v ((ζ ^ (m - 1))), conj]
    rw [map_pow v ζ, star_pow]
  exact LinearMap.congr_fun eq x

/-- The ambient trace computation gives the Hermitian inner product in
the subfield, with the degree normalization on both sides. -/
theorem recoveryWrittenTraceGram_correct (root : IsPrimitiveRoot ζ m)
    (F : IntermediateField ℚ K) {r N : ℕ} (w : Fin r → ℚ)
    (X : HermitianLattice F (Fin r) ℂ)
    (basis : Basis (Fin N) ℤ (X.carrierModule.restrictScalars ℤ))
    (gram : ∀ v, X.metric.gram v = (diagonal (fun k => (w k : F))).map v)
    (i j : Fin N) :
    let b := root.powerBasis ℚ
    let B (i : Fin N) (k : Fin r) := b.basis.equivFun (((basis i : Fin r → F) k : F) : K)
    (recoveryWrittenTraceGram (ambientProductTable m b.dim) (ambientAction m b.dim (m-1))
      w B i j : ℝ) = X.metric.inner (basis i) (basis j) := by
  classical
  intro b B
  let A := ambientAction m b.dim (m-1)
  let product (k : Fin r) := b.basis.equivFun.symm (A *ᵥ B j k) * ((basis i : Fin r → F) k : K)
  let z : K := ∑ k, (w k : K) * product k
  have bilinear (v : Place K ℂ) : v z = X.metric.bilinearAt (v.below F) (basis i) (basis j) := by
    rw [Metric.bilinearAt, Metric.form_eq, gram]
    simp only [z, map_sum, map_mul, map_ratCast, product, dotProduct,
      diagonal_map (map_zero (v.below F)), mulVec_diagonal, QL.atPlace]
    apply Finset.sum_congr rfl
    intro k _
    rw [show v (b.basis.equivFun.symm (A *ᵥ B j k)) =
      star (v ((basis j : Fin r → F) k : K)) from
        recoveryAmbientAction_conj root v (((basis j : Fin r → F) k : F) : K)]
    change _ = star (v.below F ((basis j : Fin r → F) k)) *
      ((w k : ℂ) * v.below F ((basis i : Fin r → F) k))
    change (w k : ℂ) * (star (v ((basis j : Fin r → F) k : K)) * v ((basis i : Fin r → F) k : K)) =
      star (v ((basis j : Fin r → F) k : K)) * ((w k : ℂ) * v ((basis i : Fin r → F) k : K))
    ring
  have tr : (Algebra.trace ℚ K z : ℝ) = ∑ v : Place K ℂ, (v z).re := by
    have h := congrArg Complex.re (trace_eq_sum (𝕜 := ℂ) z)
    rw [show (∑ v : Place K ℂ, v z).re = ∑ v : Place K ℂ, (v z).re from
      map_sum Complex.reAddGroupHom _ _] at h
    simpa only [Complex.ratCast_re] using h
  have numerator : (∑ k, w k * writtenPeriodTrace (ambientProductTable m b.dim)
      (periodProduct (ambientProductTable m b.dim) (A *ᵥ B j k) (B i k))) = Algebra.trace ℚ K z := by
    simp only [z, map_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [writtenPeriodTrace_eq_of_table (ambientProductTable_correct root),
      decode_periodProduct_of_table (ambientProductTable_correct root)]
    rw [show (w k : K) * product k = w k • product k from by simp [Algebra.smul_def],
      map_smul, smul_eq_mul]
    have back : b.basis.equivFun.symm (B i k) = ((basis i : Fin r → F) k : K) :=
      b.basis.equivFun.symm_apply_apply _
    rw [show (root.powerBasis ℚ).basis.equivFun = b.basis.equivFun from rfl, back]
  unfold recoveryWrittenTraceGram Metric.inner
  rw [Matrix.of_apply, numerator, Rat.cast_div, Rat.cast_natCast, tr]
  have hd : b.dim = finrank ℚ K :=
    ((finrank_eq_card_basis b.basis).trans (Fintype.card_fin _)).symm
  rw [hd]
  change mean (fun v : Place K ℂ => (v z).re) = _
  simp_rw [bilinear]
  exact mean_below (E := K) (E' := F) (𝕜 := ℂ)
    (fun v => (X.metric.bilinearAt v (basis i) (basis j)).re)

end Coordinates

end PrimeFiltration
