import PrimeFiltration.PrimePowerPlaneAccept
import PrimeFiltration.PeriodImprovementTrial
import PrimeFiltration.PeriodImprovementPullbackDecode
import PrimeFiltration.PeriodImprovementCutTransport

namespace PrimeFiltration

open QL QL.Descent Matrix Module NumberField OneField

theorem primePowerImprovementCut_map {n r : ℕ} {F J : Type} [Field F] [NumberField F]
    [Fintype J] {θ : Basis (Fin n) ℚ F} {T : Fin n → Fin n → Fin n → ℚ} (hT : IsMultiplicationTable θ T)
    (e : Fin r ≃ J) (X : Submodule ℤ (Fin r → Fin n → ℚ)) (ξ χ : Fin r → Fin n → ℚ)
    (z : Fin n → ℚ) :
    let read := periodReadTableau θ e
    let f := read ξ - (θ.equivFun.symm z) • read χ
    (writtenImprovementCut T X ξ χ z).map read =
      X.map read ⊓ LinearMap.ker ((dotProductBilin F F f).restrictScalars ℤ) := by
  intro read f
  apply Submodule.ext
  intro x
  have kernel (w : Fin r → Fin n → ℚ) : w ∈ writtenImprovementCut T X ξ χ z ↔
      w ∈ X ∧ f ⬝ᵥ read w = 0 := by
    change w ∈ X ∧ periodWrittenDot T (writtenImprovementEquation T ξ χ z) w = 0 ↔ _
    rw [periodWrittenDot_apply]
    have coords (v : Fin r → Fin n → ℚ) (u : J) :
        (periodReadTableau θ e v) u = θ.equivFun.symm (v (e.symm u)) := rfl
    have value : θ.equivFun.symm (periodDotProduct T (writtenImprovementEquation T ξ χ z) w) =
        f ⬝ᵥ read w := by
      unfold periodDotProduct
      rw [map_sum]
      simp only [decode_periodProduct_of_table hT]
      rw [dotProduct, ← e.sum_comp]
      apply Finset.sum_congr rfl
      intro k _
      simp [f, show read = periodReadTableau θ e from rfl, coords, writtenImprovementEquation, periodWrittenFieldScale,
        map_sub, decode_periodProduct_of_table hT]
    rw [← value]
    exact and_congr_right fun _ => ⟨fun h => h ▸ map_zero _, fun h =>
      θ.equivFun.symm.injective (h.trans (map_zero _).symm)⟩
  change x ∈ Submodule.map read (writtenImprovementCut T X ξ χ z) ↔
    x ∈ X.map read ∧ f ⬝ᵥ x = 0
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨h, dot⟩ := (kernel y).1 hy
    exact ⟨⟨y,h,rfl⟩,dot⟩
  · rintro ⟨⟨y,hy,rfl⟩,hd⟩
    exact ⟨y,(kernel y).2 ⟨hy,hd⟩,rfl⟩

private theorem primePowerWrittenPlanePullback_eq {n r : ℕ} {E : Type} [Field E] [NumberField E]
    {θ : Basis (Fin n) ℚ E} {T : Fin n → Fin n → Fin n → ℚ} (hT : IsMultiplicationTable θ T)
    (H : Matrix (Fin 2) (Fin 2) (Fin n → ℚ)) (ξ χ : Fin r → Fin n → ℚ) :
    let W : Matrix (Fin 2) (Fin r) E := .of ![fun i => θ.equivFun.symm (ξ i), fun i => θ.equivFun.symm (χ i)]
    (writtenPlanePullback T H ξ χ).map θ.equivFun.symm = Wᵀ * (H.map θ.equivFun.symm) * W := by
  intro W
  apply Matrix.ext
  intro i j
  have decode (a b : Fin 2) :
      θ.equivFun.symm (periodProduct T (![ξ, χ] a i) (periodProduct T (H a b) (![ξ, χ] b j))) =
        W a i * (θ.equivFun.symm (H a b) * W b j) := by
    have entry (c : Fin 2) (k : Fin r) : θ.equivFun.symm (![ξ, χ] c k) = W c k := by
      fin_cases c <;> rfl
    exact (decode_periodProduct_of_table hT _ _).trans
      (congrArg₂ (· * ·) (entry a i) ((decode_periodProduct_of_table hT _ _).trans (congrArg _ (entry b j))))
  change θ.equivFun.symm ((periodProduct T _ (periodProduct T (H 0 0) _) +
      periodProduct T _ (periodProduct T (H 0 1) _)) +
      (periodProduct T _ (periodProduct T (H 1 0) _) + periodProduct T _ (periodProduct T (H 1 1) _))) = _
  rw [map_add, map_add, map_add, decode 0 0, decode 0 1, decode 1 0, decode 1 1]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Matrix.map_apply]
  ring

theorem primePowerWrittenImprovementMajorant_eq {n r : ℕ} {E J : Type} [Field E] [NumberField E]
    {θ : Basis (Fin n) ℚ E} {T : Fin n → Fin n → Fin n → ℚ} (hT : IsMultiplicationTable θ T)
    (e : Fin r ≃ J) (Θ : ℕ) (a₀ s : ℚ) (q G : WrittenCovariance (n := n) (r := r))
    (χ : Fin r → Fin n → ℚ) (S : WrittenImprovementSample n r)
    (H : Matrix (Fin 2) (Fin 2) (Fin n → ℚ)) :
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
  intro result χ₀ ξ η P R a
  have pull := primePowerWrittenPlanePullback_eq hT H S.1 χ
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
        θ.equivFun.symm x * θ.equivFun.symm y := decode_periodProduct_of_table hT x y
    simp only [map_add, map_smul, Rat.smul_def, decode, Rat.cast_ofNat, η, χ₀]


/-- Handle the plane reply using the checked field-coordinate tests.
An accepted form changes the majorant and an accepted line cuts the
written module by its exact field equation. -/
noncomputable def primePowerWrittenImprovementReply {n r : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (Θ : ℕ) (a₀ s : ℚ) (q G : WrittenCovariance (n := n) (r := r)) (χ : Fin r → Fin n → ℚ)
    (X : Submodule ℤ (Fin r → Fin n → ℚ)) (S : WrittenImprovementSample n r) :
    WrittenPlaneReply n → Option (WrittenImprovementTrialResult n r) := by
  classical
  let w := writtenImprovementPlaneQuery Θ S.2.2
  exact Sum.elim
    (fun H => if primePowerPlaneFormAccept T a₀ w H
      then some (.inl (writtenImprovementMajorant T Θ a₀ s q G χ S H)) else none)
    (fun z => if primePowerPlaneLineAccept T w z
      then some (.inr (writtenImprovementCut T X S.1 χ z)) else none)

end PrimeFiltration
