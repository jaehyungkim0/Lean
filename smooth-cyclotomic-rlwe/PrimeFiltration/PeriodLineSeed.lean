import PrimeFiltration.PeriodWriteLinePower
import QL.Algo.Lattice.Rat.Reduce

namespace PrimeFiltration.RankOne
open QL QL.P01 OneField Matrix Module NumberField Finset

/-- The ordinary trace Gram matrix on the written basis of a line ideal. -/
def periodLineGram {n : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (h : Fin n → ℚ) (C : Matrix (Fin n) (Fin n) ℚ) : Matrix (Fin n) (Fin n) ℚ :=
  fun i j => Matrix.trace (periodRegular T (periodProduct T (periodProduct T h (C i)) (C j)))

theorem periodLineGram_poly {Γ : Ctx} {n : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ} {h : ∀ i, Fin (n i) → ℚ}
    {C : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℚ}
    (hn : PolyEnum Γ fun i => Fin (n i)) (hT : Poly Γ T) (hh : Poly Γ h) (hC : Poly Γ C) :
    Poly Γ fun i => periodLineGram (T i) (h i) (C i) := by
  apply Poly.lam hn
  apply Poly.lam hn.weaken
  let Δ := (Γ.all fun i => Fin (n i)).all fun u => Fin (n u.1)
  have i : Poly Δ fun u => u.1.2.1 := Poly.var.weaken
  have j : Poly Δ fun u => u.2.1 := Poly.var
  have entry := periodProduct_poly hT.weaken.weaken
    (periodProduct_poly hT.weaken.weaken hh.weaken.weaken (hC.weaken.weaken.app i))
    (hC.weaken.weaken.app j)
  exact Poly.trace (Poly.const (1 : ℚ)) (periodRegular_poly hT.weaken.weaken entry)

/-- An LLL vector of the dual trace Gram matrix provides the rank-one seed. -/
noncomputable def periodLineFirst {n : ℕ} (G : Matrix (Fin (n+1)) (Fin (n+1)) ℚ) :
    Fin (n+1) → ℤ :=
  lllRat G⁻¹ 0

noncomputable def periodLineWeights {n : ℕ} (G : Matrix (Fin n) (Fin n) ℚ) (z : Fin n → ℤ) :
    Fin n → ℚ :=
  G⁻¹ *ᵥ fun i => (z i : ℚ)

noncomputable def periodLineFinish {n : ℕ} (p : ℕ) (T : Fin n → Fin n → Fin n → ℚ)
    (h : Fin n → ℚ) (C : Matrix (Fin n) (Fin n) ℚ) (z : Fin n → ℤ) :
    (Fin n → ℚ) × ℚ :=
  let G := periodLineGram T h C
  let u := periodLineWeights G z
  let v := Cᵀ *ᵥ u
  let a := (p : ℚ) • periodProduct T h v
  (periodProduct T a a, (p : ℚ)^2 * ((fun i => (z i : ℚ)) ⬝ᵥ u))

/-- Compute the written integral square form and its rational metric scale. -/
noncomputable def periodLineSeed {n : ℕ} (p : ℕ) (T : Fin (n+1) → Fin (n+1) → Fin (n+1) → ℚ)
    (h : Fin (n+1) → ℚ) (C : Matrix (Fin (n+1)) (Fin (n+1)) ℚ) : (Fin (n+1) → ℚ) × ℚ :=
  periodLineFinish p T h C (periodLineFirst (periodLineGram T h C))

theorem periodLineSeed_poly {Γ : Ctx} {n p : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i+1) → Fin (n i+1) → Fin (n i+1) → ℚ} {h : ∀ i, Fin (n i+1) → ℚ}
    {C : ∀ i, Matrix (Fin (n i+1)) (Fin (n i+1)) ℚ}
    (hn : PolyU Γ n) (hp : Poly Γ p) (hT : Poly Γ T) (hh : Poly Γ h) (hC : Poly Γ C)
    (pos : ∀ i, (periodLineGram (T i) (h i) (C i)).PosDef) :
    Poly Γ fun i => periodLineSeed (p i) (T i) (h i) (C i) := by
  have en := PolyEnum.fin hn.un_succ
  have G := periodLineGram_poly en hT hh hC
  have inv := G.matrix_inv
  have basis := Poly.lllRat inv (fun i => (pos i).inv)
  have z : Poly Γ fun i => periodLineFirst (periodLineGram (T i) (h i) (C i)) :=
    basis.app Poly.fin_zero
  have zQ : Poly Γ fun i j => ((periodLineFirst (periodLineGram (T i) (h i) (C i)) j : ℤ) : ℚ) :=
    Poly.lam en ((z.weaken.app Poly.var).rat_intCast)
  have u := Poly.mulVec (Poly.const (1 : ℚ)) inv zQ
  have v := Poly.mulVec (Poly.const (1 : ℚ)) (Poly.transpose en hC en) u
  have w := periodProduct_poly hT hh v
  have a : Poly Γ fun i =>
      (p i : ℚ) • periodProduct (T i) (h i)
        ((C i)ᵀ *ᵥ periodLineWeights (periodLineGram (T i) (h i) (C i))
          (periodLineFirst (periodLineGram (T i) (h i) (C i)))) := by
    apply Poly.lam en
    exact hp.weaken.rat_natCast.rat_mul (w.weaken.app Poly.var)
  exact (periodProduct_poly hT a a).mk
    ((hp.rat_natCast.rat_pow (Poly.un_const 2)).rat_mul (Poly.dotProduct (Poly.const (1 : ℚ)) zQ u))

theorem periodLineFirst_short {n : ℕ} (G : Matrix (Fin (n+1)) (Fin (n+1)) ℚ)
    (pos : G.PosDef) :
    let z := periodLineFirst G
    let q := (fun i => (z i : ℚ)) ⬝ᵥ periodLineWeights G z
    0 < q ∧ q^(n+1) ≤ (2 : ℚ)^((n+1)*n/2) / G.det := by
  obtain ⟨ne, short⟩ := lllRat_first pos.inv
  refine ⟨quadZ_pos pos.inv ne, ?_⟩
  change quadZ G⁻¹ (lllRat G⁻¹ 0) ^ (n+1) ≤ _
  simpa only [det_nonsing_inv, Ring.inverse_eq_inv, div_eq_mul_inv] using short

variable {p n : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ F} {A : Fin n → Finset (ZMod p)}

theorem periodLineGram_eq (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ F θ A)
    (size : ∀ i, (A i).card = finrank F K)
    (h : Fin n → ℚ) (C : Matrix (Fin n) (Fin n) ℚ) (i j : Fin n) :
    let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
    periodLineGram T h C i j =
      Algebra.trace ℚ F (θ.equivFun.symm h * θ.equivFun.symm (C i) * θ.equivFun.symm (C j)) := by
  dsimp only [periodLineGram]
  rw [periodRegular_eq hz pres size, ← Algebra.trace_eq_matrix_trace θ,
    decode_periodProduct hz pres size, decode_periodProduct hz pres size]

private theorem periodLineCoordinates_eq (C : Matrix (Fin n) (Fin n) ℚ) (u : Fin n → ℚ) :
    θ.equivFun.symm (Cᵀ *ᵥ u) = ∑ j, u j • θ.equivFun.symm (C j) := by
  have eq : Cᵀ *ᵥ u = ∑ j, u j • C j := by
    funext a
    simp [mulVec, dotProduct, mul_comm]
  rw [eq, map_sum]
  simp only [map_smul]

private theorem periodTracePair (h : F) (a : Fin n → F) (u : Fin n → ℚ) (j : Fin n) :
    Algebra.trace ℚ F (h * (∑ i, u i • a i) * a j) =
      ∑ i, u i * Algebra.trace ℚ F (h * a j * a i) := by
  rw [mul_comm _ (a j), ← mul_assoc, Finset.mul_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_smul_comm, map_smul, smul_eq_mul, mul_comm (a j) h]

theorem periodLineGram_quad (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ F θ A)
    (size : ∀ i, (A i).card = finrank F K)
    (h : Fin n → ℚ) (C : Matrix (Fin n) (Fin n) ℚ) (u : Fin n → ℚ) :
    let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
    u ⬝ᵥ (periodLineGram T h C *ᵥ u) =
      Algebra.trace ℚ F (θ.equivFun.symm h * (θ.equivFun.symm (Cᵀ *ᵥ u))^2) := by
  let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
  let y := θ.equivFun.symm (Cᵀ *ᵥ u)
  change _ = Algebra.trace ℚ F (_ * y^2)
  rw [pow_two, ← mul_assoc]
  nth_rw 2 [show y = ∑ i, u i • θ.equivFun.symm (C i) from periodLineCoordinates_eq C u]
  rw [Finset.mul_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_smul_comm, map_smul, smul_eq_mul]
  congr 1
  change _ = Algebra.trace ℚ F (θ.equivFun.symm h * θ.equivFun.symm (Cᵀ *ᵥ u) * θ.equivFun.symm (C i))
  rw [periodLineCoordinates_eq, periodTracePair]
  have gram (j : Fin n) : Algebra.trace ℚ F (θ.equivFun.symm h * θ.equivFun.symm (C i) * θ.equivFun.symm (C j)) =
      periodLineGram T h C i j := (periodLineGram_eq hz pres size h C i j).symm
  simp_rw [gram]
  change (∑ j, periodLineGram T h C i j * u j) = ∑ j, u j * periodLineGram T h C i j
  exact Finset.sum_congr rfl fun j _ => mul_comm (periodLineGram T h C i j) (u j)

theorem periodLineWeights_eq (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ F θ A)
    (size : ∀ i, (A i).card = finrank F K)
    (h : Fin n → ℚ) (C : Matrix (Fin n) (Fin n) ℚ) (z : Fin n → ℤ)
    (j : Fin n)
    (nonzero : (periodLineGram (periodMultiplicationTable p (fun i => (A i).image ZMod.val)) h C).det ≠ 0) :
    let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
    let G := periodLineGram T h C
    let y := θ.equivFun.symm (Cᵀ *ᵥ periodLineWeights G z)
    Algebra.trace ℚ F (θ.equivFun.symm h * y * θ.equivFun.symm (C j)) = z j := by
  let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
  let G := periodLineGram T h C
  change Algebra.trace ℚ F (_ * θ.equivFun.symm (Cᵀ *ᵥ periodLineWeights G z) * _) = _
  rw [periodLineCoordinates_eq, periodTracePair]
  have gram (l : Fin n) : Algebra.trace ℚ F (θ.equivFun.symm h * θ.equivFun.symm (C j) * θ.equivFun.symm (C l)) =
      G j l := (periodLineGram_eq hz pres size h C j l).symm
  simp_rw [gram]
  have e := congrFun (show G *ᵥ periodLineWeights G z = (fun i => (z i : ℚ)) by
    rw [periodLineWeights, mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr nonzero), one_mulVec]) j
  simpa only [mulVec, dotProduct, mul_comm] using e

theorem periodLineFinish_spec (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ F θ A)
    (size : ∀ i, (A i).card = finrank F K)
    (h : Fin n → ℚ) (C : Matrix (Fin n) (Fin n) ℚ) (z : Fin n → ℤ)
    (nonzero : (periodLineGram (periodMultiplicationTable p (fun i => (A i).image ZMod.val)) h C).det ≠ 0) :
    let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
    let G := periodLineGram T h C
    let H := θ.equivFun.symm h
    let y := θ.equivFun.symm (Cᵀ *ᵥ periodLineWeights G z)
    let q := (fun i => (z i : ℚ)) ⬝ᵥ periodLineWeights G z
    θ.equivFun.symm (periodLineFinish p T h C z).1 = ((p:F) * (H*y))^2 ∧
      Algebra.trace ℚ F (H*y^2) = q := by
  let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
  let G := periodLineGram T h C
  let u := periodLineWeights G z
  let y := θ.equivFun.symm (Cᵀ *ᵥ u)
  let H := θ.equivFun.symm h
  refine ⟨?_, ?_⟩
  · change θ.equivFun.symm (periodProduct T ((p : ℚ) • periodProduct T h (Cᵀ *ᵥ u))
      ((p : ℚ) • periodProduct T h (Cᵀ *ᵥ u))) = ((p : F) * (H*y))^2
    rw [decode_periodProduct hz pres size, map_smul, decode_periodProduct hz pres size]
    simp only [Algebra.smul_def, map_natCast, pow_two, H, y]
  · have ysum : y = ∑ j, u j • θ.equivFun.symm (C j) := periodLineCoordinates_eq C u
    change Algebra.trace ℚ F (H * y^2) = _
    rw [pow_two, ← mul_assoc]
    nth_rw 2 [ysum]
    rw [Finset.mul_sum, map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_smul_comm, map_smul, smul_eq_mul]
    rw [show Algebra.trace ℚ F (H*y*θ.equivFun.symm (C j)) = z j from
      periodLineWeights_eq hz pres size h C z j nonzero]
    exact mul_comm _ _

end PrimeFiltration.RankOne
