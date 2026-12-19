import PrimeFiltration.SmoothTotientHermitianExactTransport

namespace PrimeFiltration

open QL QL.P01 QL.Approx Matrix Module NumberField OneField

set_option maxHeartbeats 4200000 in
/-- The exact written query used by the Hermitian block solver has a
pseudo-basis certificate over the real field of the solver. -/
theorem hermitianBlockExact_query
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
    (hT : IsMultiplicationTable (B.localizationLocalization ℚ (nonZeroDivisors ℤ) E) T) :
    let θ := B.localizationLocalization ℚ (nonZeroDivisors ℤ) E
    let e := (root.powerBasis ℚ).basis
    let z := e.equivFun (f u)
    let C := fun i => e.equivFun (f (c i : L))
    let X := fun j t => e.equivFun (f (algebraMap F L ((b j).val t)))
    let rows := blockCarrierGenerators M z C X
    let size := finrank ℤ (Submodule.span ℤ {v | v ∈ rows})
    let data := blockBasisData M z (e.equivFun 1) C X
    let input (j : Fin size) := data.1.getD j.val 0
    let gram := (ambientBlockGram M z (G.map fun v => e.equivFun (f v))).submatrix
      finSumFinEquiv.symm finSumFinEquiv.symm
    (∀ j, Function.Injective (periodIdealPairing T (periodPrefixIdealRows
      (Submodule.span ℤ (Set.range fun l a => pinv columns *ᵥ input l a)) j))) ∧
    ∃ V : LatData E (Fin (r+r)), IsEncodingOf θ (smoothRealInput columns T input gram).2 V.lat := by
  intro θ e z C X rows size data input gram
  let Z := maximalRealSubfield L
  let a := B.map (periodTransportIntegerEquiv transport.symm).toAddEquiv.toIntLinearEquiv
  let γ := a.localizationLocalization ℚ (nonZeroDivisors ℤ) Z
  let f₀ := f.comp (IsScalarTower.toAlgHom ℚ Z L)
  have equiv : γ.map transport.toLinearEquiv = θ := localization_basis_transport transport B
  have cols₀ (j : Fin n) : columns.col j = e.equivFun (f₀ (a j : Z)) := by
    change columns.col j = e.equivFun (f ((a j : Z) : L))
    rw [cols j, ← commutes]
    congr 2
    exact (transport.apply_symm_apply (B j : E)).symm
  have T₀ : IsMultiplicationTable γ T := by
    intro i j k
    have eq := hT i j k
    change T i j k = θ.repr (θ j * θ k) i at eq
    rw [← equiv] at eq
    simp only [Basis.map_apply, Basis.map_repr, LinearEquiv.trans_apply, AlgEquiv.coe_toLinearEquiv,
      ← map_mul transport] at eq
    change T i j k = γ.repr (transport.symm (transport (γ j * γ k))) i at eq
    simpa only [transport.symm_apply_apply] using eq
  let R := cmRealLattice hu (U.extend L) G gramOver
  let i : Fin r ⊕ Fin r ≃ Fin (r+r) := finSumFinEquiv
  let H := R.reindex i
  obtain ⟨v, basis, _⟩ := hermitianBlockReduction_correct root f hu U b c G gramOver
  let : R.Full := cmRealLattice_full hu (U.extend L) G gramOver
  let : H.Full := inferInstanceAs (R.reindex i).Full
  let v' := blockReindexBasis R i v
  let D := (cmBlockGram u G).submatrix i.symm i.symm
  have metric : H.metric.Over D := fun _ => rfl
  have proof := smoothRealInput_spec e f₀ a columns cols₀ T T₀ H v' D metric
  have carrier (j : Fin size) : input j = fun t => e.equivFun (f₀ ((v' j).val t)) := by
    change data.1.getD j.val 0 = _
    rw [basis, List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using j.isLt), List.getElem_ofFn]
    funext t
    rw [blockReindexBasis_apply]
    change qcoord.symm (qcoord (fun t : Fin (r+r) => e.equivFun (f₀ ((v j).val (i.symm t))))) t = _
    rw [LinearEquiv.symm_apply_apply]
    rfl
  have grams : gram = D.map (fun v => e.equivFun (f₀ v)) := by
    dsimp only [gram,z]
    rw [ambientBlockGram_correct root f u G]
    rfl
  obtain ⟨⟨_,V,_,enc⟩,inj,_⟩ := proof
  rw [← funext carrier, ← grams] at enc
  refine ⟨?_, transportLatData transport V, ?_⟩
  · simpa only [funext carrier] using inj
  · rw [transportLatData_lat, ← equiv]
    exact periodTransportEncoding transport γ _ enc

end PrimeFiltration
