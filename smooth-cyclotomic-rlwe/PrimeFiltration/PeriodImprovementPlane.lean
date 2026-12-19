import PrimeFiltration.PeriodImprovementDrawCost
import QL.P01.RankTwoOracle.Basic

namespace PrimeFiltration.OneField

open QL QL.RankTwo Matrix NumberField Module

abbrev WrittenShearQuery (n : ℕ) := ℚ × (Fin n → ℚ) × ℚ

/-- The rank-two query sent after a successful projected-norm test. -/
def writtenImprovementPlaneQuery {n : ℕ} (Θ : ℕ) (t : Fin n → ℚ) : WrittenShearQuery n :=
  ((Θ^11 : ℕ), t, (Θ^4 : ℕ))

def writtenShearGram {n : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (r : ℚ) (t : Fin n → ℚ) : Matrix (Fin 2) (Fin 2) (Fin n → ℚ) :=
  let one : Fin n → ℚ := fun _ => -1
  let mixed := -r • t
  let last := r • periodProduct T t t + r⁻¹ • one
  !![r • one, mixed; mixed, last]

theorem writtenImprovementPlaneQuery_poly {Γ : Ctx} {Θ n : Γ.ι → ℕ}
    {t : ∀ i, Fin (n i) → ℚ} (hΘ : Poly Γ Θ) (ht : Poly Γ t) :
    Poly Γ fun i => writtenImprovementPlaneQuery (Θ i) (t i) :=
  (hΘ.nat_pow (Poly.un_const 11)).rat_natCast.mk (ht.mk (hΘ.nat_pow (Poly.un_const 4)).rat_natCast)

theorem writtenShearGram_poly {Γ : Ctx} {n : Γ.ι → ℕ} {r : Γ.ι → ℚ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ} {t : ∀ i, Fin (n i) → ℚ}
    (hn : PolyU Γ n) (hT : Poly Γ T) (hr : Poly Γ r) (ht : Poly Γ t) :
    Poly Γ fun i => writtenShearGram (T i) (r i) (t i) := by
  let en := PolyEnum.fin hn
  have first : Poly Γ fun i => r i • (fun _ : Fin (n i) => (-1 : ℚ)) := by
    apply Poly.lam en
    exact hr.weaken.rat_mul (Poly.const (-1))
  have mixed : Poly Γ fun i => (-r i) • t i := by
    apply Poly.lam en
    exact hr.weaken.rat_neg.rat_mul (ht.weaken.app Poly.var)
  have square := periodProduct_poly hT ht ht
  have last : Poly Γ fun i a => r i * periodProduct (T i) (t i) (t i) a + (r i)⁻¹ * -1 := by
    apply Poly.lam en
    exact (hr.weaken.rat_mul (square.weaken.app Poly.var)).rat_add
      ((hr.rat_inv).weaken.rat_mul (Poly.const (-1)))
  apply Poly.matrix_of
  exact (first.vecCons (mixed.vecCons Poly.vecEmpty)).vecCons
    ((mixed.vecCons (last.vecCons Poly.vecEmpty)).vecCons Poly.vecEmpty)

variable {p n : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {E : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ E} {A : Fin n → Finset (ZMod p)}

theorem writtenShearGram_eq (hz : IsPrimitiveRoot ζ p)
    (pres : IsPeriodPresentation ζ E θ A) (size : ∀ i, (A i).card = finrank E K)
    (r : ℚ) (t : Fin n → ℚ) :
    let T := periodMultiplicationTable p (fun a => (A a).image ZMod.val)
    (writtenShearGram T r t).map θ.equivFun.symm = gram r (θ.equivFun.symm t) := by
  intro T
  apply Matrix.ext
  intro a b
  fin_cases a <;> fin_cases b
  · change θ.equivFun.symm (r • fun _ => (-1 : ℚ)) = (r : E)
    rw [map_smul, Rat.smul_def, decode_periodOne hz pres, mul_one]
  · change θ.equivFun.symm (-r • t) = -((r : E) * θ.equivFun.symm t)
    rw [map_smul, Rat.smul_def, Rat.cast_neg, neg_mul]
  · change θ.equivFun.symm (-r • t) = -((r : E) * θ.equivFun.symm t)
    rw [map_smul, Rat.smul_def, Rat.cast_neg, neg_mul]
  · change θ.equivFun.symm (r • periodProduct T t t + r⁻¹ • (fun _ => (-1 : ℚ))) =
      (r : E) * (θ.equivFun.symm t)^2 + (r : E)⁻¹
    rw [map_add, map_smul, map_smul, Rat.smul_def, Rat.smul_def, decode_periodProduct hz pres size,
      decode_periodOne hz pres, mul_one, Rat.cast_inv, pow_two]

/-- The exact decoding of the written plane data of an accepted draw. -/
noncomputable def writtenImprovementPlaneRead (θ : Basis (Fin n) ℚ E) (Θ : ℕ)
    (pol : IsPow2 (Θ : ℚ)) (t : Fin n → ℚ) : Query E where
  r := (writtenImprovementPlaneQuery Θ t).1
  t := θ.equivFun.symm (writtenImprovementPlaneQuery Θ t).2.1
  x := (writtenImprovementPlaneQuery Θ t).2.2
  r_pow := by
    change IsPow2 (((Θ^11 : ℕ) : ℚ))
    rw [Nat.cast_pow]
    exact_mod_cast pol.pow 11
  x_pow := by
    change IsPow2 (((Θ^4 : ℕ) : ℚ))
    rw [Nat.cast_pow]
    exact_mod_cast pol.pow 4
  one_le_x := by
    change (1 : ℚ) ≤ ((Θ^4 : ℕ) : ℚ)
    have pos : 0 < Θ := Nat.cast_pos.1 (Rat.cast_pos.1 pol.pos)
    exact_mod_cast pow_pos pos 4

end PrimeFiltration.OneField
