import PrimeFiltration.TablePivot

namespace PrimeFiltration

open QL Module NumberField Matrix OneField

noncomputable def primePowerFactorFromPrefix {n r : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (B : Matrix (Fin r) (Fin r) (Fin n → ℚ)) (selected : List (Fin r)) (i : Fin selected.length) :
    (Fin n → ℚ) × (Fin r → Fin n → ℚ) :=
  let R := periodSchur T B (selected.take i.val).get
  let j := selected.get i
  (primePowerInverse T (R j j), R j)

/-- Recompute the factors from the chosen prefixes after the search. -/
noncomputable def primePowerRecomputedFactors {n r : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (B : Matrix (Fin r) (Fin r) (Fin n → ℚ)) (order : List (Fin r)) :
    List ((Fin n → ℚ) × (Fin r → Fin n → ℚ)) :=
  List.ofFn (primePowerFactorFromPrefix T B (choosePeriodPivots T B order))

theorem primePowerRecomputedFactors_poly {Γ : Ctx} {n r : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {B : ∀ i, Matrix (Fin (r i)) (Fin (r i)) (Fin (n i) → ℚ)}
    {order : ∀ i, List (Fin (r i))}
    (hn : PolyU Γ n) (hr : PolyEnum Γ fun i => Fin (r i))
    (hT : Poly Γ T) (hB : Poly Γ B) (hOrder : Poly Γ order) :
    Poly Γ fun i => primePowerRecomputedFactors (T i) (B i) (order i) :=
  tableRecomputedFactors_poly (inverse := fun i => primePowerInverse (T i))
    (primePowerInverse_poly hn.weaken hT.weaken Poly.var) hn hr hT hB hOrder

variable {n r : ℕ} {F : Type} [Field F] [NumberField F]
  {θ : Basis (Fin n) ℚ F} {T : Fin n → Fin n → Fin n → ℚ}

/-- The Schur-based search returns the exact same written list as successive
symmetric elimination on the original matrix. -/
theorem primePowerRecomputedFactors_eq (hT : IsMultiplicationTable θ T)
    (hOne : θ.equivFun.symm (fun i => (primePowerUnitRow T i : ℚ)) = 1)
    (B : Matrix (Fin r) (Fin r) (Fin n → ℚ)) (order : List (Fin r))
    (symmetric : (B.map θ.equivFun.symm).IsSymm) :
    primePowerRecomputedFactors T B order =
      (eliminateSymmetric (periodProduct T) (primePowerInverse T) B order).2 :=
  tableRecomputedFactors_eq hT (primePowerInverse T) (primePowerInverse_eq hT hOne) B order symmetric

end PrimeFiltration
