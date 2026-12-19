import PrimeFiltration.SmoothTotientRealReadout
import PrimeFiltration.SmoothTotientExactAssembly

namespace PrimeFiltration

open QL QL.P01 QL.Approx Matrix Module NumberField OneField

/-- The real-field workflow from an integer carrier basis in ambient
coordinates to a chain in the same basis. -/
noncomputable def smoothRealWithApproximation {N n r k : ℕ} (m : ℕ) [NeZero m] {I : Interface}
    (C : Matrix (Fin N) (Fin n) ℤ) (T : Fin n → Fin n → Fin n → ℚ)
    (X : Fin k → Fin r → Fin N → ℚ) (G : Matrix (Fin r) (Fin r) (Fin N → ℚ))
    (approx : WrittenLattice n r → Alg I (List (Submodule ℤ (Fin r → Fin n → ℚ)))) :
    Alg I (List (List (Fin k → ℤ))) :=
  let D := C.map (fun z => (z : ℚ))
  let recode := smoothRealInput D T X G
  let A := realRecodeReadoutMatrix T recode.1 (fun j i => pinv D *ᵥ X j i) recode.2
  (smoothWithApproximation m C T recode.2 approx).bind fun out => Alg.step [] (realRecodeReadout A out)

set_option maxHeartbeats 2400000 in
theorem smoothRealWithApproximation_abides {m n r k : ℕ} [NeZero m]
    {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {m} ℚ K]
    {ζ : K} (root : IsPrimitiveRoot ζ m) {F : Type} [Field F] [NumberField F] [IsTotallyReal F] (embed : F →ₐ[ℚ] K)
    (b : Basis (Fin n) ℤ (𝓞 F)) (C : Matrix (Fin (root.powerBasis ℚ).dim) (Fin n) ℤ)
    (cols : ∀ j, ∑ i, (C i j : K) * ζ^i.val = embed (b j : F))
    (T : Fin n → Fin n → Fin n → ℚ)
    (hT : IsMultiplicationTable (b.localizationLocalization ℚ (nonZeroDivisors ℤ) F) T)
    (U : HermitianLattice F (Fin r)) [U.Full]
    (a : Basis (Fin k) ℤ (U.carrierModule.restrictScalars ℤ))
    (G : Matrix (Fin r) (Fin r) F) (metricOver : U.metric.Over G)
    {I : Interface} (ans : AllowedAnswers I) (ok : I.Query → Prop)
    (approx : WrittenLattice n r → Alg I (List (Submodule ℤ (Fin r → Fin n → ℚ)))) :
    let θ := b.localizationLocalization ℚ (nonZeroDivisors ℤ) F
    let e := (root.powerBasis ℚ).basis
    let X := fun j t => e.equivFun (embed ((a j).val t))
    let W := G.map (fun v : F => e.equivFun (embed v))
    (∀ (V : LatData F (Fin r)) (v : WrittenLattice n r), IsEncodingOf θ v V.lat →
      (approx v).Abides ans ok (fun raw =>
        ∃ Z : List (WrittenSaturated θ V.lat), Z.map Subtype.val = raw ∧
          let chain := chainOf WrittenSaturated.read Z
          ⊥ ∈ chain ∧ ⊤ ∈ chain ∧ ∀ g ≤ r,
            V.lat.polygon g ≤ V.lat.polygonOf chain g + 3/16 * periodExactTolerance n)) →
    (smoothRealWithApproximation m C T X W approx).Abides ans ok
      (fun out => ∃ chain : List {V : U.Saturated // U.IsTerm V},
        chain.Pairwise (· < ·) ∧ (∀ V, V ∈ chain) ∧
        List.Forall₂ (fun rows (V : {W : U.Saturated // U.IsTerm W}) => ∀ z,
          z ∈ Submodule.span ℤ {t | t ∈ rows} ↔ (a.equivFun.symm z).val ∈ V.val.val) out chain) := by
  intro θ e X W spec
  let D := C.map (fun z => (z : ℚ))
  have columns (j : Fin n) : D.col j = e.equivFun (embed (b j : F)) := by
    apply e.equivFun.symm.injective
    rw [LinearEquiv.symm_apply_apply, Basis.equivFun_symm_apply, ← cols j]
    simp [D, e, Matrix.col, PowerBasis.basis_eq_pow, Algebra.smul_def]
  let R := smoothRealInput D T X W
  obtain ⟨⟨inj,V,eq,enc⟩, _,coordinates⟩ := smoothRealInput_spec e embed b D columns T hT U a G metricOver
  have solver := smoothWithApproximation_abides root embed b C cols T hT V R.2 enc ans ok approx spec
  refine solver.bind fun out cert => Alg.Abides.step ?_
  rw [eq] at enc cert
  exact realRecodeReadout_correct hT U a _ coordinates R.1 inj R.2 enc out cert

end PrimeFiltration
