import PrimeFiltration.SmoothTotientHermitianExact
import PrimeFiltration.SmoothTotientExactTransport

namespace PrimeFiltration

open QL QL.P01 QL.Approx Matrix Module NumberField OneField

set_option maxHeartbeats 3800000 in
theorem hermitianBlockExact_transport
    {M n r k d : ℕ} [NeZero M] {F L K : Type} [Field F] [NumberField F]
    [Field L] [NumberField L] [IsCMField L] [Algebra F L] [Field K] [NumberField K] [IsCMField K]
    [IsCyclotomicExtension {M} ℚ K] {ξ : K} (root : IsPrimitiveRoot ξ M)
    (f : L →ₐ[ℚ] K) {u : L} (hu : u^2 = -1) (U : HermitianLattice F (Fin r) ℂ) [U.Full]
    (b : Basis (Fin k) ℤ (U.carrierModule.restrictScalars ℤ)) (c : Basis (Fin d) ℤ (𝓞 L))
    (G : Matrix (Fin r) (Fin r) L) (gramOver : ∀ w, (U.extend L).metric.gram w = G.map w)
    {E : Type} [Field E] [NumberField E] [IsTotallyReal E]
    (transport : maximalRealSubfield L ≃ₐ[ℚ] E) (embed : E →ₐ[ℚ] K)
    (commutes : ∀ a : maximalRealSubfield L, embed (transport a) = f (a : L))
    (B : Basis (Fin n) ℤ (𝓞 E))
    (columns : Matrix (Fin (root.powerBasis ℚ).dim) (Fin n) ℚ)
    (cols : ∀ j, columns.col j = (root.powerBasis ℚ).basis.equivFun (embed (B j : E)))
    (T : Fin n → Fin n → Fin n → ℚ)
    (hT : IsMultiplicationTable (B.localizationLocalization ℚ (nonZeroDivisors ℤ) E) T)
    {I : Interface} (ans : AllowedAnswers I) (ok : I.Query → Prop)
    (exactSolve : WrittenLattice n (r+r) → Alg I (List (List (List ℤ)))) :
    let θ := B.localizationLocalization ℚ (nonZeroDivisors ℤ) E
    let e := (root.powerBasis ℚ).basis
    (∀ (V : LatData E (Fin (r+r))) (v : WrittenLattice n (r+r)), IsEncodingOf θ v V.lat →
      (exactSolve v).Abides ans ok (IsFiltrationOver θ v V.lat)) →
    (hermitianBlockExact (M := M)
      (e.equivFun (f u)) (e.equivFun 1)
      (fun i => e.equivFun (f (c i : L)))
      (fun j t => e.equivFun (f (algebraMap F L ((b j).val t))))
      (G.map fun v => e.equivFun (f v)) columns T exactSolve).Abides ans ok (IsFiltrationInBasis U b) := by
  intro θ e checked
  let Z := maximalRealSubfield L
  let A := B.map (periodTransportIntegerEquiv transport.symm).toAddEquiv.toIntLinearEquiv
  let γ := A.localizationLocalization ℚ (nonZeroDivisors ℤ) Z
  have equiv : γ.map transport.toLinearEquiv = θ := localization_basis_transport transport B
  have colsA (j : Fin n) : columns.col j = e.equivFun (f ((A j : Z) : L)) := by
    rw [cols j, ← commutes]
    congr 2
    exact (transport.apply_symm_apply (B j : E)).symm
  have T_A : IsMultiplicationTable γ T := by
    intro i j k
    have eq := hT i j k
    change T i j k = θ.repr (θ j * θ k) i at eq
    rw [← equiv] at eq
    simp only [Basis.map_apply, Basis.map_repr, LinearEquiv.trans_apply, AlgEquiv.coe_toLinearEquiv,
      ← map_mul transport] at eq
    change T i j k = γ.repr (transport.symm (transport (γ j * γ k))) i at eq
    simpa only [transport.symm_apply_apply] using eq
  apply hermitianBlockExact_abides root f hu U b c G gramOver A columns colsA T T_A ans ok exactSolve
  intro V v enc
  apply exactSolver_abides_transport transport γ ans ok exactSolve ?_ V v enc
  rw [equiv]
  exact checked

end PrimeFiltration
