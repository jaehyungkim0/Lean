import PrimeFiltration.SmoothTotientModificationRows
import PrimeFiltration.TableApproximationAssembly
import PrimeFiltration.SmoothTotientTowerForm

namespace PrimeFiltration

open QL QL.P01 QL.Approx OneField Matrix Module NumberField

/-- Form all elementary modifications at the computed split prime and use
their certified approximate chains to reconstruct the exact chain. -/
noncomputable def smoothWithApproximation {n N r : ℕ} (m : ℕ) [NeZero m] {I : Interface}
    (C : Matrix (Fin N) (Fin n) ℤ) (T : Fin n → Fin n → Fin n → ℚ)
    (x : WrittenLattice n r)
    (approx : WrittenLattice n r → Alg I (List (Submodule ℤ (Fin r → Fin n → ℚ)))) :
    Alg I (List (List (List ℤ))) :=
  let p := leastCyclotomicSplitPrime m
  let : NeZero p := ⟨(leastCyclotomicSplitPrime_spec m).1.ne_zero⟩
  let one := tableUnit T
  let Q := tableWrittenResidueLattice (smoothModificationRows m (fun i => ⌊one i⌋) C) T x
  tableWithApproximation (p := p) T one Q x approx

set_option maxHeartbeats 2400000 in
theorem smoothWithApproximation_abides {m n r : ℕ} [NeZero m]
    {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {m} ℚ K]
    {ζ : K} (root : IsPrimitiveRoot ζ m) {F : Type} [Field F] [NumberField F] [IsTotallyReal F] (embed : F →ₐ[ℚ] K)
    (b : Basis (Fin n) ℤ (𝓞 F)) (C : Matrix (Fin (root.powerBasis ℚ).dim) (Fin n) ℤ)
    (cols : ∀ j, ∑ i, (C i j : K) * ζ^i.val = embed (b j : F))
    (T : Fin n → Fin n → Fin n → ℚ)
    (hT : IsMultiplicationTable (b.localizationLocalization ℚ (nonZeroDivisors ℤ) F) T)
    (U : LatData F (Fin r)) (x : WrittenLattice n r)
    (enc : IsEncodingOf (b.localizationLocalization ℚ (nonZeroDivisors ℤ) F) x U.lat)
    {I : Interface} (ans : AllowedAnswers I) (ok : I.Query → Prop)
    (approx : WrittenLattice n r → Alg I (List (Submodule ℤ (Fin r → Fin n → ℚ)))) :
    let θ := b.localizationLocalization ℚ (nonZeroDivisors ℤ) F
    (∀ (V : LatData F (Fin r)) (v : WrittenLattice n r), IsEncodingOf θ v V.lat →
      (approx v).Abides ans ok (fun raw =>
        ∃ W : List (WrittenSaturated θ V.lat), W.map Subtype.val = raw ∧
          let chain := chainOf WrittenSaturated.read W
          ⊥ ∈ chain ∧ ⊤ ∈ chain ∧ ∀ g ≤ r,
            V.lat.polygon g ≤ V.lat.polygonOf chain g + 3/16 * periodExactTolerance n)) →
    (smoothWithApproximation m C T x approx).Abides ans ok (IsFiltrationOver θ x U.lat) := by
  intro θ spec
  let p := leastCyclotomicSplitPrime m
  let : Fact p.Prime := ⟨(leastCyclotomicSplitPrime_spec m).1⟩
  let : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have same (j) : (b j : F) = θ j := (Basis.localizationLocalization_apply ..).symm
  have one : θ.equivFun.symm (tableUnit T) = 1 := by rw [tableUnit_correct hT, LinearEquiv.symm_apply_apply]
  have coord (z : 𝓞 F) : θ.equivFun (z : F) = fun i => ((b.equivFun z i : ℤ) : ℚ) := by
    apply θ.equivFun.symm.injective
    rw [LinearEquiv.symm_apply_apply, Basis.equivFun_symm_apply]
    conv_lhs => rw [← b.equivFun.symm_apply_apply z, Basis.equivFun_symm_apply]
    simp [← same, Algebra.smul_def]
  have rounded : (fun i => ⌊tableUnit T i⌋) = b.equivFun 1 := by
    rw [tableUnit_correct hT, ← show ((1 : 𝓞 F) : F) = 1 from rfl, coord]
    funext i
    exact Int.floor_intCast _
  obtain ⟨f,surj,span⟩ := smoothModificationRows_span root embed b C cols
  let q := RingHom.ker f
  let : q.IsMaximal := RingHom.ker_isMaximal_of_surjective f surj
  have hpq : (p : 𝓞 F) ∈ q := by
    change f (p : 𝓞 F) = 0
    rw [map_natCast, ZMod.natCast_self]
  let Q := tableWrittenResidueLattice (smoothModificationRows m (b.equivFun 1) C) T x
  have kernel : Q.map (periodReadTableau θ (Equiv.refl (Fin r))) =
      (q • U.lat.carrierModule).restrictScalars ℤ := tableWrittenResidueLattice_map hT q _ span enc
  unfold smoothWithApproximation
  simp only [rounded]
  exact tableWithApproximation_abides q hpq (f.quotientKerEquivOfSurjective surj) b same
    (tableUnit T) one hT U x enc Q kernel ans ok approx spec

end PrimeFiltration
