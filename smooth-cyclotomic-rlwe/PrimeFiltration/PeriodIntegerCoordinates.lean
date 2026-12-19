import PrimeFiltration.PeriodWrittenCarrier
import QL.Data.ZModule.Subgroup

namespace PrimeFiltration.OneField

open QL QL.P01 Matrix Module

/-- A common integer denominator for the coordinates of the input carrier. -/
def periodCarrierDenominator {n δ : ℕ} (x : WrittenLattice n δ) : ℕ :=
  ∏ i : Fin δ, max 1 (x.1 i).1

theorem periodCarrierDenominator_pos {n δ : ℕ} (x : WrittenLattice n δ) :
    0 < periodCarrierDenominator x :=
  Finset.prod_pos fun _ _ => zero_lt_one.trans_le (le_max_left _ _)

theorem periodCarrierDenominator_poly {Γ : Ctx} {n δ : Γ.ι → ℕ}
    {x : ∀ i, WrittenLattice (n i) (δ i)} (hδ : PolyU Γ δ) (hx : Poly Γ x) :
    Poly Γ fun i => periodCarrierDenominator (x i) := by
  unfold periodCarrierDenominator
  exact (Poly.finset_prod_nat (Poly.finset_univ (PolyEnum.fin hδ))
    ((Poly.const 1).nat_max ((hx.fst.weaken.app Poly.var).fst)))

def periodIntegerEmbedding {n δ : ℕ} (q : ℕ) :
    (Fin (δ*n) → ℤ) →ₗ[ℤ] (Fin δ → Fin n → ℚ) where
  toFun z := fun i j => (z (finProdFinEquiv (i,j)) : ℚ)/q
  map_add' a b := by
    funext i j
    simp [Pi.add_apply, add_div]
  map_smul' k a := by
    funext i j
    simp [Pi.smul_apply, zsmul_eq_mul, mul_div_assoc]

theorem periodIntegerEmbedding_injective {n δ q : ℕ} (hq : 0 < q) :
    Function.Injective (periodIntegerEmbedding (n := n) (δ := δ) q) := by
  intro a b h
  funext k
  obtain ⟨⟨i,j⟩,rfl⟩ := (finProdFinEquiv (m := δ) (n := n)).surjective k
  have e : (a (finProdFinEquiv (i,j)) : ℚ)/q = (b (finProdFinEquiv (i,j)) : ℚ)/q := congrFun₂ h i j
  have ec := (div_left_inj' (Nat.cast_ne_zero.2 hq.ne')).1 e
  exact_mod_cast ec

/-- Every written lattice vector has integer coordinates on the fixed
common denominator grid. -/
theorem writtenLatticeCarrier_le_periodIntegerEmbedding {n δ : ℕ} (x : WrittenLattice n δ) :
    writtenLatticeCarrier x ≤ LinearMap.range (periodIntegerEmbedding (periodCarrierDenominator x)) := by
  classical
  let q := periodCarrierDenominator x
  have qpos : 0 < q := periodCarrierDenominator_pos x
  apply Submodule.span_le.2
  rintro _ ⟨⟨i,j⟩,rfl⟩
  let d := (x.1 i).1
  by_cases dz : d = 0
  · have z : (fun a => ((x.1 i).2 j a : ℚ)/d) = 0 := by ext a; simp [dz]
    change Pi.single (M := fun _ : Fin δ => Fin n → ℚ) i (fun a => ((x.1 i).2 j a : ℚ)/d) ∈ _
    rw [z,Pi.single_zero]
    exact Submodule.zero_mem _
  have dvd : d ∣ q := by
    unfold q periodCarrierDenominator
    have max : max 1 (x.1 i).1 = d := max_eq_right (Nat.one_le_iff_ne_zero.2 dz)
    exact max ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  obtain ⟨e,he⟩ := dvd
  let f : Fin (δ*n) → ℤ := fun k =>
    let t := finProdFinEquiv.symm k
    if t.1 = i then ((x.1 i).2 j t.2)*(e : ℤ) else 0
  refine ⟨f,?_⟩
  funext u v
  change (f (finProdFinEquiv (u,v)) : ℚ)/q =
    (Pi.single (M := fun _ : Fin δ => Fin n → ℚ) i (fun a => ((x.1 i).2 j a : ℚ)/d)) u v
  by_cases hu : u = i
  · subst u
    simp only [f, Equiv.symm_apply_apply, ite_true, Int.cast_mul, Int.cast_natCast, Pi.single_eq_same]
    rw [he, Nat.cast_mul, mul_div_mul_right _ _ (by
      have : 0 < e := Nat.pos_of_ne_zero fun eq => qpos.ne' (by rw [he,eq,mul_zero])
      positivity : (e : ℚ) ≠ 0)]
  · simp [f,hu,Pi.single_eq_of_ne]

end PrimeFiltration.OneField
