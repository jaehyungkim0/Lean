import PrimeFiltration.PeriodResidue
import PrimeFiltration.PeriodIdealNorm

namespace PrimeFiltration.OneField

open QL QL.P01 Matrix Module NumberField

/-- Integral period rows for p times one and for each period minus its
residue. The written period coordinates of one are all minus one. -/
def periodResidueKernelRows {n : ℕ} (p : ℕ) (counts : Fin n → ℕ) :
    Fin n ⊕ Unit → Fin n → ℤ
  | .inl j => fun k => (if k = j then 1 else 0) + (counts j : ℤ)
  | .inr _ => fun _ => -(p : ℤ)

variable {p n : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ F} {A : Fin n → Finset (ZMod p)}

set_option maxHeartbeats 1800000 in
/-- These n+1 explicitly written rows generate the prime ideal as an
additive group. -/
theorem periodResidueKernelRows_span (hp : 2 < p) (hz : IsPrimitiveRoot ζ p)
    (pres : IsPeriodPresentation ζ F θ A) :
    let q := periodResiduePrime hp hz F
    NumberFields.grp (q : FractionalIdealOf F) =
      Submodule.span ℤ (Set.range fun j =>
        θ.equivFun.symm (fun k =>
          (periodResidueKernelRows p (fun a => (A a).card) j k : ℚ))) := by
  classical
  intro q
  have int (j : Fin n) : IsIntegral ℤ (θ j) := by
    apply (isIntegral_algebraMap_iff (B := K)).mp
    change IsIntegral ℤ (θ j : K)
    rw [pres.2.2.2 j]
    exact IsIntegral.sum _ fun t _ => (hz.isIntegral (Fact.out : p.Prime).pos).pow t.val
  let b (j : Fin n) : 𝓞 F := ⟨θ j, int j⟩
  let rho := periodResidueMap hp hz F
  let e (j : Fin n) := b j - ((A j).card : 𝓞 F)
  let rows : Fin n ⊕ Unit → 𝓞 F := Sum.elim e (fun _ => (p : 𝓞 F))
  let kGroup := Submodule.span ℤ (Set.range rows)
  have memE (j : Fin n) : e j ∈ q := by
    change rho (b j - ((A j).card : 𝓞 F)) = 0
    rw [map_sub, map_natCast, sub_eq_zero]
    exact periodResidueMap_basis hp hz pres j (int j)
  have memP : (p : 𝓞 F) ∈ q := by
    change rho (p : 𝓞 F) = 0
    exact (map_natCast rho p).trans (ZMod.natCast_self p)
  have span : q.restrictScalars ℤ = kGroup := by
    apply le_antisymm _ (Submodule.span_le.2 ?_)
    · intro u hu
      obtain ⟨c,hc,-⟩ := (periodIntegralExpansion hz pres (u : F)).1 u.2
      let t : ℤ := ∑ j, c j * ((A j).card : ℤ)
      have sum : ∑ j, c j • b j = u := by
        apply RingOfIntegers.coe_injective
        rw [map_sum]
        simp only [map_zsmul]
        change ∑ j, c j • θ j = (u : F)
        simpa only [Int.cast_smul_eq_zsmul ℚ] using hc
      have evalj (j : Fin n) : rho (b j) = ((A j).card : ZMod p) := by
        have zz : rho (b j - ((A j).card : 𝓞 F)) = 0 := memE j
        rwa [map_sub, map_natCast, sub_eq_zero] at zz
      have eval : (t : ZMod p) = rho u := by
        rw [← sum, map_sum]
        simp [t, evalj, zsmul_eq_mul]
      have zero : (t : ZMod p) = 0 := eval.trans hu
      obtain ⟨m,hm⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd t p).1 zero
      have expansion : u = (∑ j, c j • e j) + m • (p : 𝓞 F) := by
        simp only [e, smul_sub, Finset.sum_sub_distrib, sum]
        have tc : (∑ j, c j • ((A j).card : 𝓞 F)) = (t : 𝓞 F) := by
          simp [t, Int.cast_sum, Int.cast_mul, zsmul_eq_mul]
        rw [tc, hm, Int.cast_mul, Int.cast_natCast, zsmul_eq_mul, mul_comm (m : 𝓞 F)]
        abel
      rw [expansion]
      exact Submodule.add_mem _ (Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨.inl j,rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨.inr (),rfl⟩))
    · rintro u ⟨j,rfl⟩
      cases j with
      | inl j => exact memE j
      | inr _ => exact memP
  have one : θ.equivFun.symm (fun _ => (-1 : ℚ)) = 1 := decode_periodOne hz pres
  have row (j : Fin n ⊕ Unit) :
      θ.equivFun.symm (fun k => (periodResidueKernelRows p (fun a => (A a).card) j k : ℚ)) =
        (rows j : F) := by
    cases j with
    | inl j =>
      have f : (fun k => (periodResidueKernelRows p (fun a => (A a).card) (.inl j) k : ℚ)) =
          (Pi.single j 1 : Fin n → ℚ) - ((A j).card : ℚ) • (fun _ => (-1 : ℚ)) := by
        funext k
        by_cases eq : k = j <;> simp [periodResidueKernelRows, eq]
      rw [f, map_sub, map_smul, one, Basis.equivFun_symm_single]
      change θ j - ((A j).card : ℚ) • (1 : F) = ((b j - ((A j).card : 𝓞 F) : 𝓞 F) : F)
      change _ = algebraMap (𝓞 F) F (b j - ((A j).card : 𝓞 F))
      rw [map_sub, map_natCast]
      simp [b, Algebra.smul_def]
      rfl
    | inr j =>
      have f : (fun k => (periodResidueKernelRows p (fun a => (A a).card) (.inr j) k : ℚ)) =
          (p : ℚ) • (fun _ => (-1 : ℚ)) := by
        funext k
        simp [periodResidueKernelRows]
      rw [f, map_smul, one]
      simp [rows, Algebra.smul_def]
  have grp : NumberFields.grp (q : FractionalIdealOf F) =
      (q.restrictScalars ℤ).map ((Algebra.linearMap (𝓞 F) F).restrictScalars ℤ) := by
    ext z
    change z ∈ (q : FractionalIdealOf F) ↔ _
    rw [FractionalIdeal.mem_coeIdeal]
    rfl
  rw [grp, span, Submodule.map_span, ← Set.range_comp]
  exact congrArg (Submodule.span ℤ) (congrArg Set.range (funext fun j => (row j).symm))

end PrimeFiltration.OneField
