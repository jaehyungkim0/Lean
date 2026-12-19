import PrimeFiltration.PrimePowerResidueRows
import PrimeFiltration.PeriodWrittenFreePlane

namespace PrimeFiltration

open QL QL.P01 QL.RankTwo OneField Matrix Module NumberField

/-- The written plane uses the actual coordinates of the unit. -/
def tableWrittenPlaneGram {n : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (one : Fin n → ℚ) (r : ℚ) (t : Fin n → ℚ) : Matrix (Fin 2) (Fin 2) (Fin n → ℚ) :=
  let mixed := -r • t
  let last := r • periodProduct T t t + r⁻¹ • one
  !![r • one, mixed; mixed, last]

theorem tableWrittenPlaneGram_poly {Γ : Ctx} {n : Γ.ι → ℕ} {r : Γ.ι → ℚ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ} {one t : ∀ i, Fin (n i) → ℚ}
    (hn : PolyU Γ n) (hT : Poly Γ T) (hOne : Poly Γ one) (hr : Poly Γ r) (ht : Poly Γ t) :
    Poly Γ fun i => tableWrittenPlaneGram (T i) (one i) (r i) (t i) := by
  let en := PolyEnum.fin hn
  have first : Poly Γ fun i => r i • one i := by
    apply Poly.lam en
    exact hr.weaken.rat_mul (hOne.weaken.app Poly.var)
  have mixed : Poly Γ fun i => (-r i) • t i := by
    apply Poly.lam en
    exact hr.weaken.rat_neg.rat_mul (ht.weaken.app Poly.var)
  have square := periodProduct_poly hT ht ht
  have last : Poly Γ fun i a => r i * periodProduct (T i) (t i) (t i) a +
      (r i)⁻¹ * one i a := by
    apply Poly.lam en
    exact (hr.weaken.rat_mul (square.weaken.app Poly.var)).rat_add
      (hr.rat_inv.weaken.rat_mul (hOne.weaken.app Poly.var))
  apply Poly.matrix_of
  exact (first.vecCons (mixed.vecCons Poly.vecEmpty)).vecCons
    ((mixed.vecCons (last.vecCons Poly.vecEmpty)).vecCons Poly.vecEmpty)

theorem tableWrittenPlaneGram_eq {n : ℕ}
    {E : Type} [Field E] [NumberField E] {θ : Basis (Fin n) ℚ E}
    {T : Fin n → Fin n → Fin n → ℚ} (hT : IsMultiplicationTable θ T)
    (one : Fin n → ℚ) (hOne : θ.equivFun.symm one = 1) (r : ℚ) (t : Fin n → ℚ) :
    (tableWrittenPlaneGram T one r t).map θ.equivFun.symm = gram r (θ.equivFun.symm t) := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j
  · change θ.equivFun.symm (r • one) = (r : E)
    rw [map_smul, Rat.smul_def, hOne, mul_one]
  · change θ.equivFun.symm (-r • t) = -((r : E) * θ.equivFun.symm t)
    rw [map_smul, Rat.smul_def, Rat.cast_neg, neg_mul]
  · change θ.equivFun.symm (-r • t) = -((r : E) * θ.equivFun.symm t)
    rw [map_smul, Rat.smul_def, Rat.cast_neg, neg_mul]
  · change θ.equivFun.symm (r • periodProduct T t t + r⁻¹ • one) =
      (r : E) * (θ.equivFun.symm t)^2 + (r : E)⁻¹
    rw [map_add, map_smul, map_smul, Rat.smul_def, Rat.smul_def, decode_periodProduct_of_table hT,
      hOne, mul_one, Rat.cast_inv, pow_two]

def tableWrittenFreePlane {n : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (one : Fin n → ℚ) (q : WrittenShearQuery n) : WrittenLattice n 2 :=
  (fun _ => (1, 1), tableWrittenPlaneGram T one q.1 q.2.1)

theorem tableWrittenFreePlane_poly {Γ : Ctx} {n : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ} {one : ∀ i, Fin (n i) → ℚ} {q : ∀ i, WrittenShearQuery (n i)}
    (hn : PolyU Γ n) (hT : Poly Γ T) (hOne : Poly Γ one) (hq : Poly Γ q) :
    Poly Γ fun i => tableWrittenFreePlane (T i) (one i) (q i) := by
  have identity : Poly Γ fun i => (1 : Matrix (Fin (n i)) (Fin (n i)) ℤ) :=
    Poly.matrix_one (Poly.const (1 : ℤ)) (PolyEnum.fin hn)
  have pair : Poly Γ fun i => ((1 : ℕ), (1 : Matrix (Fin (n i)) (Fin (n i)) ℤ)) :=
    (Poly.const _).mk identity
  exact (Poly.lam (PolyEnum.fin (Poly.un_const 2)) pair.weaken).mk
    (tableWrittenPlaneGram_poly hn hT hOne hq.fst hq.snd.fst)

theorem tableWrittenFreePlane_spec {n : ℕ}
    {K : Type} [Field K] [NumberField K] {E : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ E}
    {T : Fin n → Fin n → Fin n → ℚ} (hT : IsMultiplicationTable θ T)
    (B : Basis (Fin n) ℤ (𝓞 E)) (hB : ∀ i, (B i : E) = θ i)
    (one : Fin n → ℚ) (hOne : θ.equivFun.symm one = 1)
    (Θ : ℕ) (pol : IsPow2 (Θ : ℚ)) (t : Fin n → ℚ) :
    let q := writtenImprovementPlaneRead θ Θ pol t
    IsEncodingOf θ (tableWrittenFreePlane T one (writtenImprovementPlaneQuery Θ t)) q.lat := by
  intro q
  let x := tableWrittenFreePlane T one (writtenImprovementPlaneQuery Θ t)
  have id (i : Fin 2) (j : Fin n) : idealVector θ x i j = θ j := by
    apply θ.equivFun.injective
    simp only [idealVector, LinearEquiv.apply_symm_apply, x, tableWrittenFreePlane, Basis.equivFun_apply]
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
  · dsimp only [x, tableWrittenFreePlane]
    rw [tableWrittenPlaneGram_eq hT one hOne]
    exact plane_over q.r_pos q.t

end PrimeFiltration
