import PrimeFiltration.PeriodFieldEncodingMap

namespace PrimeFiltration.OneField

open QL QL.P01 NumberField Module

variable {F E : Type} [Field F] [NumberField F] [IsTotallyReal F]
    [Field E] [NumberField E] [IsTotallyReal E]
    (e : F ≃ₐ[ℚ] E) {n δ : ℕ} (θ : Basis (Fin n) ℚ F) (x : WrittenLattice n δ)
    (U : HermitianLattice F (Fin δ))

omit [IsTotallyReal F] [IsTotallyReal E] in
private theorem periodTransportGeneration_list (rows : List (List (List ℤ))) (W : List U.Saturated) :
    List.Forall₂ (Generate θ x) rows W ↔
    List.Forall₂ (Generate (θ.map e.toLinearEquiv) x) rows (W.map (periodTransportSat e U)) := by
  induction W generalizing rows with
  | nil => cases rows <;> simp
  | cons A W ih =>
    cases rows with
    | nil => simp
    | cons row rows =>
      simp only [List.map_cons,List.forall₂_cons]
      exact and_congr (periodTransportGenerate e θ x A row) (ih rows)

private theorem periodTransportFiltration_list (rows : List (List (List ℤ))) (W : List U.Saturated) :
    (List.Forall₂ (Generate θ x) rows W ∧ W.Pairwise (·.1 < ·.1) ∧ ∀ A, A ∈ W ↔ IsTerm U A) ↔
    (List.Forall₂ (Generate (θ.map e.toLinearEquiv) x) rows (W.map (periodTransportSat e U)) ∧
      (W.map (periodTransportSat e U)).Pairwise (·.1 < ·.1) ∧
      ∀ A, A ∈ W.map (periodTransportSat e U) ↔ IsTerm (periodTransportLattice e U) A) := by
  let φ := periodTransportSat e U
  refine and_congr (periodTransportGeneration_list e θ x U rows W) (and_congr ?_ ?_)
  · rw [List.pairwise_map]
    exact ⟨fun h => h.imp fun {_ _} e => φ.lt_iff_lt.2 e,
      fun h => h.imp fun {_ _} e => φ.lt_iff_lt.1 e⟩
  · have terms (A : U.Saturated) : IsTerm U A ↔ IsTerm (periodTransportLattice e U) (φ A) := by
      rw [isTerm_iff_library,isTerm_iff_library]
      exact periodTransportSat_term e U A
    have mem (A : U.Saturated) : φ A ∈ W.map φ ↔ A ∈ W := by
      simp only [List.mem_map]
      exact ⟨fun ⟨B,m,e⟩ => φ.injective e ▸ m, fun m => ⟨A,m,rfl⟩⟩
    exact ⟨fun h A => by
      obtain ⟨C,rfl⟩ := φ.surjective A
      exact (mem C).trans ((h C).trans (terms C)),
      fun h A => (mem A).symm.trans ((h (φ A)).trans (terms A).symm)⟩

/-- The same written rows specify the same canonical filtration after
transport to an isomorphic number field. -/
theorem periodTransportFiltration_iff (rows : List (List (List ℤ))) :
    IsFiltrationOver θ x U rows ↔
      IsFiltrationOver (θ.map e.toLinearEquiv) x (periodTransportLattice e U) rows := by
  let φ := periodTransportSat e U
  constructor
  · rintro ⟨W,h⟩
    exact ⟨W.map φ,(periodTransportFiltration_list e θ x U rows W).1 h⟩
  · rintro ⟨W,h⟩
    let V := W.map φ.symm
    have comp : (φ : U.Saturated → (periodTransportLattice e U).Saturated) ∘ φ.symm = id :=
      funext φ.apply_symm_apply
    have eq : V.map φ = W := by simp only [V,List.map_map,comp,List.map_id]
    exact ⟨V,(periodTransportFiltration_list e θ x U rows V).2 (eq.symm ▸ h)⟩

end PrimeFiltration.OneField
