import PrimeFiltration.PrimePowerResidueRows
import PrimeFiltration.PeriodWrittenFreePlane

namespace PrimeFiltration

open QL QL.P01 QL.RankTwo OneField Matrix Module NumberField

/-- The written plane uses the actual coordinates of the unit. -/
def primePowerWrittenPlaneGram {n : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (r : ℚ) (t : Fin n → ℚ) : Matrix (Fin 2) (Fin 2) (Fin n → ℚ) :=
  let one := (fun i => (primePowerUnitRow T i : ℚ))
  let mixed := -r • t
  let last := r • periodProduct T t t + r⁻¹ • one
  !![r • one, mixed; mixed, last]

theorem primePowerWrittenPlaneGram_poly {Γ : Ctx} {n : Γ.ι → ℕ} {r : Γ.ι → ℚ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ} {t : ∀ i, Fin (n i) → ℚ}
    (hn : PolyU Γ n) (hT : Poly Γ T) (hr : Poly Γ r) (ht : Poly Γ t) :
    Poly Γ fun i => primePowerWrittenPlaneGram (T i) (r i) (t i) := by
  let en := PolyEnum.fin hn
  have one := primePowerUnitRow_poly hn hT
  have first : Poly Γ fun i => r i • (fun j => (primePowerUnitRow (T i) j : ℚ)) := by
    apply Poly.lam en
    exact hr.weaken.rat_mul (one.weaken.app Poly.var).rat_intCast
  have mixed : Poly Γ fun i => (-r i) • t i := by
    apply Poly.lam en
    exact hr.weaken.rat_neg.rat_mul (ht.weaken.app Poly.var)
  have square := periodProduct_poly hT ht ht
  have last : Poly Γ fun i a => r i * periodProduct (T i) (t i) (t i) a +
      (r i)⁻¹ * (primePowerUnitRow (T i) a : ℚ) := by
    apply Poly.lam en
    exact (hr.weaken.rat_mul (square.weaken.app Poly.var)).rat_add
      (hr.rat_inv.weaken.rat_mul (one.weaken.app Poly.var).rat_intCast)
  apply Poly.matrix_of
  exact (first.vecCons (mixed.vecCons Poly.vecEmpty)).vecCons
    ((mixed.vecCons (last.vecCons Poly.vecEmpty)).vecCons Poly.vecEmpty)

theorem primePowerWrittenPlaneGram_eq {p a n : ℕ} [Fact p.Prime]
    {E : Type} [Field E] [NumberField E] {θ : Basis (Fin n) ℚ E}
    {T : Fin n → Fin n → Fin n → ℚ} (hT : IsMultiplicationTable θ T)
    (D : PrimePowerRealTraceData p a θ) (r : ℚ) (t : Fin n → ℚ) :
    (primePowerWrittenPlaneGram T r t).map θ.equivFun.symm = gram r (θ.equivFun.symm t) := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j
  · change θ.equivFun.symm (r • (fun i => (primePowerUnitRow T i : ℚ))) = (r : E)
    rw [map_smul, Rat.smul_def, primePowerUnitRow_eq hT D, mul_one]
  · change θ.equivFun.symm (-r • t) = -((r : E) * θ.equivFun.symm t)
    rw [map_smul, Rat.smul_def, Rat.cast_neg, neg_mul]
  · change θ.equivFun.symm (-r • t) = -((r : E) * θ.equivFun.symm t)
    rw [map_smul, Rat.smul_def, Rat.cast_neg, neg_mul]
  · change θ.equivFun.symm (r • periodProduct T t t + r⁻¹ • (fun i => (primePowerUnitRow T i : ℚ))) =
      (r : E) * (θ.equivFun.symm t)^2 + (r : E)⁻¹
    rw [map_add, map_smul, map_smul, Rat.smul_def, Rat.smul_def, decode_periodProduct_of_table hT,
      primePowerUnitRow_eq hT D, mul_one, Rat.cast_inv, pow_two]

def primePowerWrittenFreePlane {n : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (q : WrittenShearQuery n) : WrittenLattice n 2 :=
  (fun _ => (1, 1), primePowerWrittenPlaneGram T q.1 q.2.1)

theorem primePowerWrittenFreePlane_poly {Γ : Ctx} {n : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ} {q : ∀ i, WrittenShearQuery (n i)}
    (hn : PolyU Γ n) (hT : Poly Γ T) (hq : Poly Γ q) :
    Poly Γ fun i => primePowerWrittenFreePlane (T i) (q i) := by
  have identity : Poly Γ fun i => (1 : Matrix (Fin (n i)) (Fin (n i)) ℤ) :=
    Poly.matrix_one (Poly.const (1 : ℤ)) (PolyEnum.fin hn)
  have pair : Poly Γ fun i => ((1 : ℕ), (1 : Matrix (Fin (n i)) (Fin (n i)) ℤ)) :=
    (Poly.const _).mk identity
  exact (Poly.lam (PolyEnum.fin (Poly.un_const 2)) pair.weaken).mk
    (primePowerWrittenPlaneGram_poly hn hT hq.fst hq.snd.fst)

theorem primePowerWrittenFreePlane_spec {p a n m : ℕ} [Fact p.Prime]
    {K : Type} [Field K] [NumberField K] {E : IntermediateField ℚ K}
    {z : K} {θ : Basis (Fin n) ℚ E} {A : Fin n → Finset (ZMod m)}
    {T : Fin n → Fin n → Fin n → ℚ} (hT : IsMultiplicationTable θ T)
    (pres : IsPrimePowerPeriodPresentation z E θ A) (D : PrimePowerRealTraceData p a θ)
    (Θ : ℕ) (pol : IsPow2 (Θ : ℚ)) (t : Fin n → ℚ) :
    let q := writtenImprovementPlaneRead θ Θ pol t
    IsEncodingOf θ (primePowerWrittenFreePlane T (writtenImprovementPlaneQuery Θ t)) q.lat := by
  intro q
  let x := primePowerWrittenFreePlane T (writtenImprovementPlaneQuery Θ t)
  obtain ⟨B, hB⟩ := pres.2.1
  have id (i : Fin 2) (j : Fin n) : idealVector θ x i j = θ j := by
    apply θ.equivFun.injective
    simp only [idealVector, LinearEquiv.apply_symm_apply, x, primePowerWrittenFreePlane, Basis.equivFun_apply]
    funext k
    simp only [Nat.cast_one, div_one, Basis.repr_self, Finsupp.single_apply, Matrix.one_apply]
    by_cases e : j = k <;> simp [e]
  refine ⟨fun i => ⟨isHNF_one, ⟨⟨le_rfl, fun j => ?_⟩, fun d h => h.1⟩⟩, fun y => ?_, ?_⟩
  · change IsIntegral ℤ (((1 : ℕ) : E) * idealVector θ x i j)
    simpa only [Nat.cast_one, one_mul, id, ← hB] using (show IsIntegral ℤ (B j : E) from (B j).2)
  · change y ∈ (plane q.r_pos q.t).carrierModule ↔
      ∀ i, y i ∈ Submodule.span ℤ (Set.range (idealVector θ x i))
    rw [mem_plane q.r_pos q.t]
    refine forall_congr' fun i => ?_
    rw [show idealVector θ x i = θ from funext (id i)]
    constructor
    · intro int
      let j : 𝓞 E := ⟨y i, int⟩
      apply (Submodule.mem_span_range_iff_exists_fun ℤ).mpr
      refine ⟨fun k => B.repr j k, ?_⟩
      have eq := congrArg (fun b : 𝓞 E => (b : E)) (B.sum_repr j)
      simpa only [map_sum, map_zsmul, hB, show (j : E) = y i from rfl] using eq
    · intro mem
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp mem
      rw [← hc]
      exact IsIntegral.sum _ fun j _ => by rw [← hB]; exact (B j).2.zsmul (c j)
  · dsimp only [x, primePowerWrittenFreePlane]
    rw [primePowerWrittenPlaneGram_eq hT D]
    exact plane_over q.r_pos q.t

end PrimeFiltration
