import PrimeFiltration.PeriodImprovementPlaneLineSpec

namespace PrimeFiltration.OneField

open QL QL.P01 QL.RankTwo Matrix Module NumberField

/-- Encode the free plane in the given absolute integral period basis. -/
def writtenPeriodFreePlane {n : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (q : WrittenShearQuery n) : WrittenLattice n 2 :=
  ((fun _ => (1,1)), writtenShearGram T q.1 q.2.1)

theorem writtenPeriodFreePlane_poly {Γ : Ctx} {n : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ} {q : ∀ i, WrittenShearQuery (n i)}
    (hn : PolyU Γ n) (hT : Poly Γ T) (hq : Poly Γ q) :
    Poly Γ fun i => writtenPeriodFreePlane (T i) (q i) := by
  have identity : Poly Γ fun i => (1 : Matrix (Fin (n i)) (Fin (n i)) ℤ) :=
    Poly.matrix_one (Poly.const (1 : ℤ)) (PolyEnum.fin hn)
  have pair : Poly Γ fun i => ((1 : ℕ),(1 : Matrix (Fin (n i)) (Fin (n i)) ℤ)) :=
    (Poly.const _).mk identity
  exact (Poly.lam (PolyEnum.fin (Poly.un_const 2)) pair.weaken).mk
    (writtenShearGram_poly hn hT hq.fst hq.snd.fst)

variable {p n : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {E : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ E} {A : Fin n → Finset (ZMod p)}

theorem writtenPeriodFreePlane_spec (hz : IsPrimitiveRoot ζ p)
    (pres : IsPeriodPresentation ζ E θ A) (size : ∀ i, (A i).card = finrank E K)
    (Θ : ℕ) (pol : IsPow2 (Θ : ℚ)) (t : Fin n → ℚ) :
    let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
    let q := writtenImprovementPlaneRead θ Θ pol t
    IsEncodingOf θ (writtenPeriodFreePlane T (writtenImprovementPlaneQuery Θ t)) q.lat := by
  intro T q
  let x := writtenPeriodFreePlane T (writtenImprovementPlaneQuery Θ t)
  have id (i : Fin 2) (j : Fin n) : idealVector θ x i j = θ j := by
    apply θ.equivFun.injective
    simp only [idealVector, LinearEquiv.apply_symm_apply, x, writtenPeriodFreePlane, Basis.equivFun_apply]
    funext k
    simp only [Nat.cast_one, div_one, Basis.repr_self, Finsupp.single_apply, Matrix.one_apply]
    by_cases e : j = k <;> simp [e]
  have int (j : Fin n) : IsIntegral ℤ (θ j) := by
    apply (isIntegral_algebraMap_iff (B := K)).mp
    change IsIntegral ℤ (θ j : K)
    rw [pres.2.2.2 j]
    exact IsIntegral.sum _ fun a _ => (hz.isIntegral (Fact.out : p.Prime).pos).pow a.val
  refine ⟨fun i => ⟨isHNF_one, ⟨⟨le_rfl,fun j => ?_⟩,fun d h => h.1⟩⟩, fun y => ?_, ?_⟩
  · change IsIntegral ℤ (((1 : ℕ) : E) * idealVector θ x i j)
    simpa only [Nat.cast_one, one_mul, id] using int j
  · change y ∈ (plane q.r_pos q.t).carrierModule ↔
      ∀ i, y i ∈ Submodule.span ℤ (Set.range (idealVector θ x i))
    rw [mem_plane q.r_pos q.t]
    refine forall_congr' fun i => ?_
    rw [show idealVector θ x i = θ from funext (id i)]
    exact (periodIntegralExpansion hz pres (y i)).trans ⟨
      fun ⟨a,ha,_⟩ => (Submodule.mem_span_range_iff_exists_fun ℤ).2
        ⟨a, by simpa [Int.cast_smul_eq_zsmul] using ha⟩,
      fun h => by
        have basis := (periodIntegerBasis_isIdealBasis hz pres).span_eq
        rw [basis] at h
        exact (periodIntegralExpansion hz pres _).1 (isIntegral_iff_mem_one.2 h)⟩
  · dsimp only [x, writtenPeriodFreePlane]
    rw [writtenShearGram_eq hz pres size]
    exact plane_over q.r_pos q.t

end PrimeFiltration.OneField
