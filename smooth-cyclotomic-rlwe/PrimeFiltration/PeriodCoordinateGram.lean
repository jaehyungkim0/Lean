import PrimeFiltration.PeriodIntegerCoordinates
import PrimeFiltration.PeriodLatticeSamplerWrite
import PrimeFiltration.PeriodSaturatedGram
import PrimeFiltration.PrimePowerSamplerWrite
import QL.P01.Data.Input.Checks
import QL.Algo.Lattice.Given.Sizes

namespace PrimeFiltration.OneField

open QL QL.P01 Matrix Module NumberField

/-- The axes of the common denominator grid, in rational period coordinates. -/
def periodCoordinateAxes {n δ : ℕ} (q : ℕ) (k : Fin (δ*n)) (i : Fin δ) (a : Fin n) : ℚ :=
  if k = finProdFinEquiv (i,a) then 1/(q : ℚ) else 0

theorem periodCoordinateAxes_poly {Γ : Ctx} {n δ q : Γ.ι → ℕ}
    (hn : PolyU Γ n) (hδ : PolyU Γ δ) (hq : Poly Γ q) :
    Poly Γ fun i => periodCoordinateAxes (n := n i) (δ := δ i) (q i) := by
  apply Poly.lam (PolyEnum.fin (hδ.un_mul hn))
  apply Poly.lam (PolyEnum.fin hδ).weaken
  apply Poly.lam (PolyEnum.fin hn).weaken.weaken
  unfold periodCoordinateAxes
  poly

/-- Trace Gram matrix for the common denominator grid. -/
def periodCoordinateGram {n δ : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (H : WrittenCovariance (n := n) (r := δ)) (q : ℕ) :
    Matrix (Fin (δ*n)) (Fin (δ*n)) ℚ :=
  periodLatticeTrGram T (periodCoordinateAxes q) H

theorem periodCoordinateGram_poly {Γ : Ctx} {n δ q : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {H : ∀ i, WrittenCovariance (n := n i) (r := δ i)}
    (hn : PolyU Γ n) (hδ : PolyU Γ δ) (hT : Poly Γ T) (hH : Poly Γ H) (hq : Poly Γ q) :
    Poly Γ fun i => periodCoordinateGram (T i) (H i) (q i) :=
  periodLatticeTrGram_poly hn hδ (hδ.un_mul hn) hT (periodCoordinateAxes_poly hn hδ hq) hH

variable {n δ q : ℕ} {F : Type} [Field F] [NumberField F] {θ : Basis (Fin n) ℚ F}

private noncomputable def decodedAxes (θ : Basis (Fin n) ℚ F) (δ q : ℕ) :
    Fin (δ*n) → Fin δ → F := fun k i => θ.equivFun.symm (periodCoordinateAxes q k i)

private theorem decodedAxes_sum (c : Fin (δ*n) → ℚ) (i : Fin δ) :
    (∑ k, c k • decodedAxes θ δ q k) i =
      θ.equivFun.symm (fun a => c (finProdFinEquiv (i,a)) / (q : ℚ)) := by
  apply θ.equivFun.injective
  rw [LinearEquiv.apply_symm_apply, Finset.sum_apply, map_sum]
  have axis (k : Fin (δ*n)) :
      θ.equivFun (c k • decodedAxes θ δ q k i) = c k • periodCoordinateAxes q k i := by
    rw [map_smul]
    exact congrArg (c k • ·) (θ.equivFun.apply_symm_apply _)
  funext a
  simp only [Pi.smul_apply, axis, Finset.sum_apply, smul_eq_mul, periodCoordinateAxes, mul_ite,
    mul_zero, mul_one_div, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private theorem decodedAxes_independent (hq : 0 < q) : LinearIndependent ℚ (decodedAxes θ δ q) := by
  apply Fintype.linearIndependent_iff.2
  intro c h k
  obtain ⟨⟨i,a⟩,rfl⟩ := (finProdFinEquiv (m := δ) (n := n)).surjective k
  have zero := congrArg (fun v : Fin δ → F => v i) h
  rw [decodedAxes_sum, Pi.zero_apply, ← map_zero θ.equivFun.symm] at zero
  have e := congrFun (θ.equivFun.symm.injective zero) a
  exact (div_eq_zero_iff.mp e).resolve_right (Nat.cast_ne_zero.2 hq.ne')

theorem periodIntegerEmbedding_decode (θ : Basis (Fin n) ℚ F) (q : ℕ)
    (z : Fin (δ*n) → ℤ) :
    periodReadTableau θ (Equiv.refl (Fin δ)) (periodIntegerEmbedding q z) =
      ∑ k, (z k : ℚ) • decodedAxes θ δ q k := by
  funext i
  rw [decodedAxes_sum]
  rfl

theorem periodCoordinateGram_posDef_of_table [IsTotallyReal F]
    {T : Fin n → Fin n → Fin n → ℚ} (hT : IsMultiplicationTable θ T)
    (x : WrittenLattice n δ) (U : HermitianLattice F (Fin δ)) (hx : IsEncodingOf θ x U)
    (hq : 0 < q) : (periodCoordinateGram T x.2 q).PosDef := by
  rw [periodCoordinateGram, PrimeFiltration.periodLatticeTrGram_eq_of_table hT]
  exact posDef_trGram hx.2.2.totPos (decodedAxes_independent hq)

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {E : IntermediateField ℚ K}
    {β : Basis (Fin n) ℚ E} {A : Fin n → Finset (ZMod p)} [IsTotallyReal E]

theorem periodCoordinateGram_posDef (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ E β A)
    (size : ∀ i, (A i).card = finrank E K)
    (x : WrittenLattice n δ) (U : HermitianLattice E (Fin δ)) (hx : IsEncodingOf β x U)
    (hq : 0 < q) :
    let T := periodMultiplicationTable p (fun a => (A a).image ZMod.val)
    (periodCoordinateGram T x.2 q).PosDef := by
  exact periodCoordinateGram_posDef_of_table (periodMultiplicationTable_eq hz pres size) x U hx hq

end PrimeFiltration.OneField
