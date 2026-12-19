import PrimeFiltration.PeriodDeterminantInput
import QL.Data.ZModule.Basis

namespace PrimeFiltration.RankOne
open QL OneField NumberField Matrix Module Submodule Finset
open scoped Pointwise

private theorem productEntries {n : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (x y : Fin n → ℚ) (i : Fin n) :
    periodProduct T x y i = ∑ j, ∑ k, T i k j * (x k * y j) := by
  simp only [periodProduct, periodRegular, mulVec, dotProduct, Matrix.of_apply, Finset.sum_mul, mul_assoc]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

private theorem periodProduct_swap {n : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (x y : Fin n → ℚ) : periodProduct T x y =
      periodProduct (fun i j k => T i k j) y x := by
  funext i
  rw [productEntries, productEntries, Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by rw [mul_comm (x j) (y k)]

private def productOnRight {n : ℕ} (T : Fin n → Fin n → Fin n → ℚ) (x : Fin n → ℚ) :
    (Fin n → ℚ) →ₗ[ℤ] (Fin n → ℚ) :=
  ((periodRegular T x).mulVecLin).restrictScalars ℤ

/-- The products of written generators. A multiplication table is all the
operation needs, even for the complexity bounds on invalid inputs. -/
def periodProductSet {n : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (s t : Set (Fin n → ℚ)) : Set (Fin n → ℚ) :=
  Set.image2 (periodProduct T) s t

private theorem span_periodProduct_spans {n : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (s t : Set (Fin n → ℚ)) :
    span ℤ (periodProductSet T (span ℤ s : Set _) (span ℤ t : Set _)) =
      span ℤ (periodProductSet T s t) := by
  let Z := span ℤ (periodProductSet T s t)
  have first (b : Fin n → ℚ) (hb : b ∈ t) {a : Fin n → ℚ} (ha : a ∈ span ℤ s) :
      periodProduct T a b ∈ Z := by
    rw [periodProduct_swap]
    let f := productOnRight (fun i j k => T i k j) b
    change f a ∈ Z
    exact (span_le.2 (show s ⊆ Z.comap f from fun x hx => by
      change periodProduct (fun i j k => T i k j) b x ∈ Z
      rw [← periodProduct_swap]
      exact subset_span ⟨x, hx, b, hb, rfl⟩) ha : a ∈ Z.comap f)
  apply le_antisymm
  · apply span_le.2
    rintro _ ⟨a, ha, b, hb, rfl⟩
    let f := productOnRight T a
    change f b ∈ Z
    exact (span_le.2 (show t ⊆ Z.comap f from fun x hx => first x hx ha) hb :
      b ∈ Z.comap f)
  · exact span_mono (Set.image2_subset (subset_span) (subset_span))

private theorem periodCoordDim (n : ℕ) : QCoord.dim (Fin n → ℚ) = n := by
  change Enumeration.card (Fin n) * 1 = n
  simp

/-- One exact generator multiplication followed by a basis compression. -/
noncomputable def multiplyPeriodGenerators {n : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (C : Matrix (Fin n) (Fin n) ℚ) (X : Submodule ℤ (Fin n → ℚ)) :
    Submodule ℤ (Fin n → ℚ) :=
  span ℤ (Set.range fun j : Fin n × Fin n => periodProduct T (rankBasis n X j.1) (C j.2))

theorem multiplyPeriodGenerators_poly {Γ : Ctx} {n : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {C : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℚ} {X : ∀ i, Submodule ℤ (Fin (n i) → ℚ)}
    (hn : PolyEnum Γ fun i => Fin (n i)) (hT : Poly Γ T) (hC : Poly Γ C) (hX : Poly Γ X) :
    Poly Γ fun i => multiplyPeriodGenerators (T i) (C i) (X i) := by
  have hb := hX.rankBasis hn
  have pairs : Poly Γ fun i (j : Fin (n i) × Fin (n i)) =>
      periodProduct (T i) (rankBasis (n i) (X i) j.1) (C i j.2) := by
    apply Poly.lam (hn.prod hn)
    exact periodProduct_poly hT.weaken (hb.weaken.app Poly.var.fst) (hC.weaken.app Poly.var.snd)
  exact Poly.zspan_range (Poly.lam hn (Poly.const (0 : ℚ))) pairs

theorem multiplyPeriodGenerators_span {n : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (C : Matrix (Fin n) (Fin n) ℚ) (s : Set (Fin n → ℚ)) (fg : (span ℤ s).FG) :
    multiplyPeriodGenerators T C (span ℤ s) = span ℤ (periodProductSet T s (Set.range C)) := by
  let R := rankBasis n (span ℤ s)
  have hs : span ℤ (Set.range R) = span ℤ s :=
    span_rankBasis fg ((finrank_le_qdim _).trans (periodCoordDim n).le)
  have rangeEq : Set.range (fun j : Fin n × Fin n => periodProduct T (R j.1) (C j.2)) =
      periodProductSet T (Set.range R) (Set.range C) := by
    ext a
    constructor
    · rintro ⟨⟨j,k⟩, rfl⟩
      exact ⟨R j, ⟨j,rfl⟩, C k, ⟨k,rfl⟩, rfl⟩
    · rintro ⟨_, ⟨j,rfl⟩, _, ⟨k,rfl⟩, rfl⟩
      exact ⟨(j,k), rfl⟩
  unfold multiplyPeriodGenerators
  rw [rangeEq, ← span_periodProduct_spans, hs, span_periodProduct_spans]

/-- Product heights add, including a single table height and the cost of
summing at most `n^2` terms. This applies to uncompressed generating sets. -/
theorem periodProductSet_height {n t a b : ℕ} {T : Fin n → Fin n → Fin n → ℚ}
    {s u : Set (Fin n → ℚ)}
    (tab : HtOn t fun q => ∃ i j k, q = T i j k)
    (hx : CoordHt a s) (hy : CoordHt b u) :
    CoordHt (t + (a+b) + 2*n) (periodProductSet T s u) := by
  apply coordHt_vec.2
  have card : Fintype.card (Fin n × Fin n) ≤ 2^(2*n) := by
    simp only [Fintype.card_prod, Fintype.card_fin, two_mul, pow_add]
    exact Nat.mul_le_mul (Nat.lt_two_pow_self.le) (Nat.lt_two_pow_self.le)
  refine (tab.dot ((coordHt_vec.1 hx).mul (coordHt_vec.1 hy)) card).mono ?_
  rintro q ⟨_, ⟨x, hxs, y, hyu, rfl⟩, i, rfl⟩
  refine ⟨fun jk => T i jk.2 jk.1, fun jk => x jk.2 * y jk.1, ?_, ?_, ?_⟩
  · intro j
    exact ⟨i,j.2,j.1,rfl⟩
  · intro j
    exact ⟨x j.2, y j.1, ⟨x, hxs, j.2, rfl⟩, ⟨y, hyu, j.1, rfl⟩, rfl⟩
  · rw [productEntries, dotProduct, Fintype.sum_prod_type]

end PrimeFiltration.RankOne
