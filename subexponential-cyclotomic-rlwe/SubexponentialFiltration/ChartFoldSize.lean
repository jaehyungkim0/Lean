import QL.Data.ZModule.Size
import QL.Num.Nat.Size

namespace SubexponentialFiltration

open QL Submodule

/-- Every intermediate chart intersection has small canonical coordinates:
it is inside the fixed parent and contains the same rational multiple of
every parent vector. This keeps the bit bound independent of the number
of intersection steps. -/
theorem boundedIndexGroup_small {Γ : Ctx} {V : Γ.ι → Type}
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℚ (V i)] [∀ i, Enc (V i)] [∀ i, QCoord (V i)]
    [PCoord V] {X : ∀ i, Submodule ℤ (V i)} {q : Γ.ι → ℕ}
    (zero : Poly Γ (fun i => (0 : V i))) (dim : PBd Γ (fun i => QCoord.dim (V i)))
    (parent : Poly Γ X) (fg : ∀ i, (X i).FG) (hq : Poly Γ q) (pos : ∀ i, 0 < q i) :
    Small Γ (fun i => Submodule ℤ (V i))
      (fun i Y => Y ≤ X i ∧ ∀ x ∈ X i, q i • x ∈ Y) := by
  refine (Small.subgroup zero dim parent.leafCount (hq.un_size.bd.add parent.leafCount)).mono ?_
  rintro i Y ⟨sub,large⟩
  have hY := (fg i).of_le sub
  let S (j : Fin (Module.finrank ℤ (X i))) := q i • zBasis (X i) j
  have den : zDen Y ≤ zDen (X i) :=
    Nat.le_of_dvd (zDen_pos (fg i)) (zDen_dvd hY fun x hx => (zDen_spec (fg i)).2 x (sub hx))
  refine ⟨hY,den.trans (zDen_le_leafCount (fg i)),Set.range S,?_⟩
  refine ⟨?_,?_,?_⟩
  · rintro _ ⟨j,rfl⟩
    exact large _ ((isBasis_zBasis (fg i)).mem j)
  · have contains : (X i : Set (V i)) ⊆ span ℚ (Set.range S) := by
      change X i ≤ (span ℚ (Set.range S)).restrictScalars ℤ
      refine (isBasis_zBasis (fg i)).spannedLattice_eq.ge.trans ?_
      apply span_le.mpr
      rintro _ ⟨j,rfl⟩
      change zBasis (X i) j ∈ span ℚ (Set.range S)
      have includes : S j ∈ span ℚ (Set.range S) := subset_span ⟨j,rfl⟩
      have v := (span ℚ (Set.range S)).smul_mem ((q i : ℚ)⁻¹) includes
      simpa [S,← Nat.cast_smul_eq_nsmul ℚ (q i),smul_smul,ne_of_gt (pos i)] using v
    exact fun x hx => contains (sub hx)
  · rintro _ ⟨j,rfl⟩ k
    have pow := Nat.cast_le_two_pow_size (K := ℚ) (q i)
    rw [show qcoord (S j) = q i • qcoord (zBasis (X i) j) from map_nsmul _ _ _]
    change |(q i : ℚ) * qcoord (zBasis (X i) j) k| ≤ _
    rw [abs_mul, Nat.abs_cast, pow_add]
    exact mul_le_mul pow (abs_qcoord_zBasis_le (X i) j k) (abs_nonneg _) (by positivity)

end SubexponentialFiltration
