import PrimeFiltration.PrimePowerResidue
import PrimeFiltration.PrimePowerSamplerWrite
import PrimeFiltration.PeriodIdealNorm

namespace PrimeFiltration

open QL QL.P01 OneField Module NumberField

/-- The integral coordinates of `1` are minus one in the zero-residue
block and zero elsewhere. The trace test identifies that block. -/
def primePowerUnitRow {n : ℕ} (T : Fin n → Fin n → Fin n → ℚ) (i : Fin n) : ℤ :=
  if (∑ j, T j i j) = 0 then 0 else -1

theorem primePowerUnitRow_poly {Γ : Ctx} {n : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    (hn : PolyU Γ n) (hT : Poly Γ T) : Poly Γ (fun i => primePowerUnitRow (T i)) := by
  let en := PolyEnum.fin hn
  apply Poly.lam en
  let Δ := Γ.all (fun i => Fin (n i))
  have trace : Poly Δ (fun z => ∑ j, T z.1 j z.2.1 j) := by
    apply Poly.finset_sum (Poly.const (1 : ℚ)) (Poly.finset_univ en.weaken)
    exact ((hT.weaken.weaken.app Poly.var).app Poly.var.weaken).app Poly.var
  exact Poly.ite' (trace.eq (Poly.const 0)) (Poly.const (0 : ℤ)) (Poly.const (-1 : ℤ))

theorem primePowerUnitRow_eq {p a n : ℕ} [hp : Fact p.Prime]
    {F : Type} [Field F] [NumberField F] {θ : Basis (Fin n) ℚ F}
    {T : Fin n → Fin n → Fin n → ℚ} (hT : IsMultiplicationTable θ T)
    (D : PrimePowerRealTraceData p a θ) :
    θ.equivFun.symm (fun i => (primePowerUnitRow T i : ℚ)) = 1 := by
  classical
  have dim : (finrank ℚ F : ℚ) * D.relativeDegree =
      (p ^ D.precedingExponent : ℚ) * (p - 1) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) D.degree_eq
    simpa [Nat.cast_sub hp.out.one_lt.le] using h
  have one := (primePowerGramBlock_zero_sum θ D.label {0} _ _ _ (by positivity) (by positivity)
    dim D.trace_eq D.gram_eq).2
  have eq (i : Fin n) : primePowerUnitRow T i = if D.label i = {0} then -1 else 0 := by
    have trace : (∑ j, T j i j) = Algebra.trace ℚ F (θ i) := by
      rw [Algebra.trace_eq_matrix_trace θ, Matrix.trace]
      apply Finset.sum_congr rfl
      intro j _
      rw [Matrix.diag_apply, Algebra.leftMulMatrix_eq_repr_mul]
      exact hT j i j
    have nz : (p ^ D.precedingExponent : ℚ) ≠ 0 := by positivity
    unfold primePowerUnitRow
    rw [trace, D.trace_eq]
    by_cases hi : D.label i = {0} <;> simp [hi, nz]
  rw [Basis.equivFun_symm_apply]
  simp only [eq, apply_ite (fun k : ℤ => (k : ℚ)), Int.cast_neg, Int.cast_zero, Int.cast_one,
    ite_smul, zero_smul, neg_smul, one_smul, ← Finset.sum_filter]
  rw [Finset.sum_neg_distrib]
  have h := congrArg Neg.neg one
  rw [neg_neg] at h
  convert h using 1
  congr 1

/-- Written generators of the prime-power residue kernel. -/
def primePowerResidueKernelRows {n : ℕ} (p : ℕ) (T : Fin n → Fin n → Fin n → ℚ)
    (counts : Fin n → ℕ) : Fin n ⊕ Unit → Fin n → ℤ
  | .inl j => fun i => (Pi.single j (1 : ℤ) : Fin n → ℤ) i - (counts j : ℤ) * primePowerUnitRow T i
  | .inr _ => fun i => (p : ℤ) * primePowerUnitRow T i

/-- These written generators recover the residue kernel as a
fractional ideal in the actual field coordinates. -/
theorem primePowerResidueKernelRows_span {p a n : ℕ} [Fact p.Prime]
    {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {p ^ (a + 1)} ℚ K]
    {ζ : K} (root : IsPrimitiveRoot ζ (p ^ (a + 1))) {F : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ F} {cells : Fin n → Finset (ZMod (p ^ (a + 1)))}
    (pres : IsPrimePowerPeriodPresentation ζ F θ cells)
    (data : PrimePowerRealTraceData p a θ)
    {T : Fin n → Fin n → Fin n → ℚ} (hT : IsMultiplicationTable θ T) :
    let q := primePowerResiduePrime root F
    NumberFields.grp (q : FractionalIdealOf F) =
      Submodule.span ℤ (Set.range fun j =>
        θ.equivFun.symm (fun i => (primePowerResidueKernelRows p T (fun k => (cells k).card) j i : ℚ))) := by
  classical
  intro q
  obtain ⟨B, hB⟩ := pres.2.1
  let counts (i : Fin n) := (cells i).card
  let rows : Fin n ⊕ Unit → 𝓞 F := Sum.elim (fun i => B i - (counts i : 𝓞 F))
    (fun _ => (p : 𝓞 F))
  have residue (i : Fin n) : primePowerResidueMap root F (B i) = (counts i : ZMod p) :=
    primePowerResidueMap_period root F (cells i) (B i) ((congrArg (fun x : F => (x : K)) (hB i)).trans (pres.1 i))
  have span : q.restrictScalars ℤ = Submodule.span ℤ (Set.range rows) :=
    primePowerResiduePrime_span root F B counts residue
  have grp : NumberFields.grp (q : FractionalIdealOf F) =
      (q.restrictScalars ℤ).map ((Algebra.linearMap (𝓞 F) F).restrictScalars ℤ) := by
    ext z
    change z ∈ (q : FractionalIdealOf F) ↔ _
    rw [FractionalIdeal.mem_coeIdeal]
    rfl
  rw [grp, span, Submodule.map_span, ← Set.range_comp]
  congr 2
  funext j
  have one := primePowerUnitRow_eq hT data
  cases j with
  | inl j =>
    have eq : (fun i => (primePowerResidueKernelRows p T counts (.inl j) i : ℚ)) =
        Pi.single j 1 - (counts j : ℚ) • (fun i => (primePowerUnitRow T i : ℚ)) := by
      funext i
      simp [primePowerResidueKernelRows, Pi.single_apply]
    change (B j - (counts j : 𝓞 F) : 𝓞 F).1 = _
    rw [eq, map_sub, map_smul, one, Basis.equivFun_symm_single, Algebra.smul_def, map_natCast, mul_one]
    change algebraMap (𝓞 F) F (B j - (counts j : 𝓞 F)) = _
    rw [map_sub, map_natCast]
    exact congrArg (fun z : F => z - (counts j : F)) (hB j)
  | inr j =>
    have eq : (fun i => (primePowerResidueKernelRows p T counts (.inr j) i : ℚ)) =
        (p : ℚ) • (fun i => (primePowerUnitRow T i : ℚ)) := by
      funext i
      simp [primePowerResidueKernelRows]
    change algebraMap (𝓞 F) F (p : 𝓞 F) = _
    rw [eq, map_smul, one, Algebra.smul_def, map_natCast, map_natCast, mul_one]

end PrimeFiltration
