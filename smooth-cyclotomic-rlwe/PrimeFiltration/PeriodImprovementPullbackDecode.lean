import PrimeFiltration.PeriodImprovementPullbackCost
import PrimeFiltration.PeriodImprovementPullbackGeometry

namespace PrimeFiltration.OneField

open QL QL.Descent Matrix NumberField Module

variable {p n r : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {E : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ E} {A : Fin n → Finset (ZMod p)} {J : Type} [Fintype J]

omit [Fintype J] in
theorem writtenImprovementMajorant_eq (hz : IsPrimitiveRoot ζ p)
    (pres : IsPeriodPresentation ζ E θ A) (size : ∀ i, (A i).card = finrank E K)
    (e : Fin r ≃ J) (Θ : ℕ) (a₀ s : ℚ) (q G : WrittenCovariance (n := n) (r := r))
    (χ : Fin r → Fin n → ℚ) (S : WrittenImprovementSample n r)
    (H : Matrix (Fin 2) (Fin 2) (Fin n → ℚ)) :
    let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
    let result := writtenImprovementMajorant T Θ a₀ s q G χ S H
    let χ₀ := fun i => θ.equivFun.symm (χ (e.symm i))
    let ξ := fun i => θ.equivFun.symm (S.1 (e.symm i))
    let η := fun i => θ.equivFun.symm (S.2.1 (e.symm i))
    let P := periodPlaneMap ξ χ₀
    let R := (Θ : ℚ)^11
    let a := 3/2*a₀*(Θ : ℚ)^4
    decodeTableauForm θ e result.1 = decodeTableauForm θ e q + Pᵀ*(H.map θ.equivFun.symm)*P ∧
      decodeTableauForm θ e result.2.1 = (3 : E) • decodeTableauForm θ e G +
        ((3*a*R : ℚ) : E) • sqf η + ((3*a/R : ℚ) : E) • sqf χ₀ := by
  intro T result χ₀ ξ η P R a
  have pull := writtenPlanePullback_eq hz pres size H S.1 χ
  let W : Matrix (Fin 2) (Fin r) E := .of ![fun i => θ.equivFun.symm (S.1 i),
    fun i => θ.equivFun.symm (χ i)]
  change (writtenPlanePullback T H S.1 χ).map θ.equivFun.symm = Wᵀ * H.map θ.equivFun.symm * W at pull
  have feq : W.submatrix id e.symm = P := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> rfl
  have eq : (Wᵀ * (H.map θ.equivFun.symm) * W).submatrix e.symm e.symm =
      Pᵀ * (H.map θ.equivFun.symm) * P := by
    rw [← feq, Matrix.transpose_submatrix]
    rw [Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,
      Matrix.submatrix_mul _ _ _ id _ Function.bijective_id, Matrix.submatrix_id_id]
  refine ⟨?_, ?_⟩
  · apply Matrix.ext
    intro i j
    change θ.equivFun.symm (q (e.symm i) (e.symm j) +
        writtenPlanePullback T H S.1 χ (e.symm i) (e.symm j)) = _
    rw [map_add]
    exact congrArg (_ + ·) ((congrFun₂ pull (e.symm i) (e.symm j)).trans (congrFun₂ eq i j))
  · apply Matrix.ext
    intro i j
    change θ.equivFun.symm ((3 : ℚ) • G (e.symm i) (e.symm j) +
        (3*a*R) • periodProduct T (S.2.1 (e.symm i)) (S.2.1 (e.symm j)) +
        (3*a/R) • periodProduct T (χ (e.symm i)) (χ (e.symm j))) =
      (3 : E)*θ.equivFun.symm (G (e.symm i) (e.symm j)) +
        (3*a*R : ℚ) * (η i*η j) + (3*a/R : ℚ) * (χ₀ i*χ₀ j)
    have decode (x y : Fin n → ℚ) : θ.equivFun.symm (periodProduct T x y) =
        θ.equivFun.symm x * θ.equivFun.symm y := decode_periodProduct hz pres size x y
    simp only [map_add, map_smul, Rat.smul_def, decode, Rat.cast_ofNat, η, χ₀]

end PrimeFiltration.OneField
