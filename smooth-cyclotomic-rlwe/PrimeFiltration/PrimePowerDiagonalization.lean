import PrimeFiltration.TableDiagonalization

namespace PrimeFiltration

open QL QL.Descent Module NumberField Matrix OneField

variable {n r : ℕ} {F : Type} [Field F] [NumberField F]
  {θ : Basis (Fin n) ℚ F} {T : Fin n → Fin n → Fin n → ℚ}

/-- All-place PSD inputs give zero residual and positive pivot weights even
when some leading principal minors vanish. The factors decode over the
original field independently of the field degree. -/
theorem primePowerDiagonalization_sound (hT : IsMultiplicationTable θ T)
    (hOne : θ.equivFun.symm (fun i => (primePowerUnitRow T i : ℚ)) = 1)
    (v₀ : Place F) (B : Matrix (Fin r) (Fin r) (Fin n → ℚ))
    (psd : ∀ v : Place F, ((B.map θ.equivFun.symm).map v).PosSemidef) :
    let out := eliminateSymmetric (periodProduct T) (primePowerInverse T) B (List.finRange r)
    let ds := out.2.map fun t => (θ.equivFun.symm t.1, fun j => θ.equivFun.symm (t.2 j))
    out.1 = 0 ∧ (ds.map fun t => weightedOuter (· * ·) t.1 t.2).sum = B.map θ.equivFun.symm ∧
      ∀ t ∈ ds, ∀ v : Place F, 0 < v t.1 :=
  tableDiagonalization_sound hT (primePowerInverse T) (primePowerInverse_eq hT hOne) v₀ B psd

/-- The exact real square-root factors of the written diagonalization
have the input covariance at every real place. -/
theorem primePowerDiagonalization_covariance (hT : IsMultiplicationTable θ T)
    (hOne : θ.equivFun.symm (fun i => (primePowerUnitRow T i : ℚ)) = 1)
    (v₀ : Place F) (B : Matrix (Fin r) (Fin r) (Fin n → ℚ))
    (psd : ∀ v : Place F, ((B.map θ.equivFun.symm).map v).PosSemidef) (v : Place F) :
    let factors := (eliminateSymmetric (periodProduct T) (primePowerInverse T) B (List.finRange r)).2
    (factors.map (fun t => sqf (fun j =>
      √(v (θ.equivFun.symm t.1)) * v (θ.equivFun.symm (t.2 j))))).sum =
      (B.map θ.equivFun.symm).map v :=
  tableDiagonalization_covariance hT (primePowerInverse T) (primePowerInverse_eq hT hOne) v₀ B psd v

end PrimeFiltration
