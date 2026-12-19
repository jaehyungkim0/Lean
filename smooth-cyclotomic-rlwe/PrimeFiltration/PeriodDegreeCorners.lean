import PrimeFiltration.PeriodDegreePoint
import QL.P01.Approx.Rules
import QL.P01.Exact.Vertices
import QLStatement.P01.Text.Three.Tests

namespace PrimeFiltration.OneField

open QL QL.P01 QL.Approx Matrix Module NumberField

/-- Test all chords of the written degree points, using rational powers. -/
noncomputable def writtenDegreeCorners {n δ : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (H : WrittenCovariance (n := n) (r := δ)) (W : List (Submodule ℤ (Fin δ → Fin n → ℚ))) :
    List (ℕ × ℚ) := by
  classical
  let points := W.map (writtenDegreePoint T H)
  exact points.filter (fun a => Test.IsCorner points a)

private theorem chord_compare (N : ℝ) (hN : 0 < N) (u v w : ℝ) (a b c : ℕ) :
    Real.exp (-N*w)^a < Real.exp (-N*u)^b * Real.exp (-N*v)^c ↔
      (b : ℝ)*u + (c : ℝ)*v < (a : ℝ)*w := by
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_lt_exp]
  have l : (a : ℝ) * (-N*w) = -(N*((a : ℝ)*w)) := by ring
  have r : (b : ℝ) * (-N*u) + (c : ℝ) * (-N*v) = -(N*((b : ℝ)*u+(c : ℝ)*v)) := by ring
  rw [l,r,neg_lt_neg_iff, mul_lt_mul_iff_of_pos_left hN]

private theorem corner_same_rank (N : ℝ) (hN : 0 < N) (u w : ℝ) :
    Real.exp (-N*w) ≤ Real.exp (-N*u) ↔ u ≤ w := by
  rw [Real.exp_le_exp]
  have l : -N*w = -(N*w) := by ring
  have r : -N*u = -(N*u) := by ring
  rw [l,r,neg_le_neg_iff,mul_le_mul_iff_of_pos_left hN]

variable {p n δ : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ F} {A : Fin n → Finset (ZMod p)} [IsTotallyReal F]

set_option maxHeartbeats 2200000 in
theorem writtenDegreeCorners_spec_of_table {n δ : ℕ} {L : Type} [Field L] [NumberField L] [IsTotallyReal L]
    {β : Basis (Fin n) ℚ L} {T : Fin n → Fin n → Fin n → ℚ}
    (hT : IsMultiplicationTable β T) (hD : writtenPeriodDiscriminant T = (NumberField.discr L : ℚ))
    (x : WrittenLattice n δ) (U : HermitianLattice L (Fin δ)) (hx : IsEncodingOf β x U)
    (W : List (WrittenSaturated β U)) (h₀ : ⊥ ∈ chainOf WrittenSaturated.read W)
    (h₁ : ⊤ ∈ chainOf WrittenSaturated.read W) (q : ℕ × ℚ) :
    q ∈ writtenDegreeCorners T x.2 (W.map Subtype.val) ↔
      ∃ Y ∈ W, U.degree.OnVertex (chainOf WrittenSaturated.read W) Y.read ∧
        q = writtenDegreePoint T x.2 Y.1 := by
  classical
  let point (Y : WrittenSaturated β U) := writtenDegreePoint T x.2 Y.1
  let points := W.map point
  let D := U.degree
  have hn : 0 < n := by rw [← Fintype.card_fin n, ← finrank_eq_card_basis β]; exact finrank_pos
  have cpos : (0 : ℝ) < 2*n := by positivity
  have hp1 (Y : WrittenSaturated β U) : (point Y).1 = D.rk Y.read :=
    (writtenDegreePoint_spec_of_table hT hD x U hx Y).1
  have hp2 (Y : WrittenSaturated β U) : ((point Y).2 : ℝ) = Real.exp (-(2*n*D.deg Y.read)) :=
    (writtenDegreePoint_spec_of_table hT hD x U hx Y).2
  have mem (Y : WrittenSaturated β U) (hY : Y ∈ W) :
      Test.IsCorner points (point Y) ↔ D.OnVertex (chainOf WrittenSaturated.read W) Y.read := by
    rw [D.onVertex_iff h₀ h₁ (mem_chainOf.2 ⟨Y,hY,rfl⟩)]
    have all (P : U.Saturated → Prop) :
        (∀ y ∈ chainOf WrittenSaturated.read W, P y) ↔ (∀ b ∈ W, P b.read) := by
      constructor
      · intro h b hb; exact h _ (mem_chainOf.2 ⟨b,hb,rfl⟩)
      · intro h b hb
        obtain ⟨c,hc,rfl⟩ := mem_chainOf.1 hb
        exact h c hc
    simp only [Test.IsCorner, points, List.forall_mem_map, all, hp1]
    apply and_congr
    · apply forall₂_congr
      intro V hV
      apply forall_congr'
      intro _
      rw [← Rat.cast_le (K := ℝ), hp2, hp2]
      simpa only [neg_mul] using corner_same_rank (2*n) cpos (D.deg V.read) (D.deg Y.read)
    · apply forall₂_congr
      intro V hV
      apply forall₂_congr
      intro X hX
      apply forall₂_congr
      intro below above
      rw [← Rat.cast_lt (K := ℝ), Rat.cast_pow, Rat.cast_mul, Rat.cast_pow, Rat.cast_pow, hp2, hp2, hp2,
        ← Nat.cast_sub (below.trans above).le, ← Nat.cast_sub above.le, ← Nat.cast_sub below.le]
      simpa only [neg_mul] using chord_compare (2*n) cpos (D.deg V.read) (D.deg X.read) (D.deg Y.read)
        (D.rk X.read-D.rk V.read) (D.rk X.read-D.rk Y.read) (D.rk Y.read-D.rk V.read)
  unfold writtenDegreeCorners
  simp only [List.map_map, Function.comp_def]
  change q ∈ points.filter (fun a => Test.IsCorner points a) ↔ _
  rw [List.mem_filter]
  constructor
  · rintro ⟨hq, test⟩
    obtain ⟨Y,hY,rfl⟩ := List.mem_map.1 hq
    exact ⟨Y,hY,(mem Y hY).1 (of_decide_eq_true test),rfl⟩
  · rintro ⟨Y,hY,vertex,rfl⟩
    exact ⟨List.mem_map_of_mem hY,decide_eq_true ((mem Y hY).2 vertex)⟩

theorem writtenDegreeCorners_spec (hz : IsPrimitiveRoot ζ p)
    (pres : IsPeriodPresentation ζ F θ A) (size : ∀ i, (A i).card = finrank F K)
    (x : WrittenLattice n δ) (U : HermitianLattice F (Fin δ)) (hx : IsEncodingOf θ x U)
    (W : List (WrittenSaturated θ U)) (h₀ : ⊥ ∈ chainOf WrittenSaturated.read W)
    (h₁ : ⊤ ∈ chainOf WrittenSaturated.read W) (q : ℕ × ℚ) :
    let T := periodMultiplicationTable p (fun a => (A a).image ZMod.val)
    q ∈ writtenDegreeCorners T x.2 (W.map Subtype.val) ↔
      ∃ Y ∈ W, U.degree.OnVertex (chainOf WrittenSaturated.read W) Y.read ∧
        q = writtenDegreePoint T x.2 Y.1 :=
  writtenDegreeCorners_spec_of_table (periodMultiplicationTable_eq hz pres size)
    (writtenPeriodDiscriminant_eq hz pres size) x U hx W h₀ h₁ q

end PrimeFiltration.OneField
