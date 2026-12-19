import SubexponentialFiltration.DeterminantTable

namespace SubexponentialFiltration

open QL QL.P01 PrimeFiltration OneField Module NumberField

theorem binaryDetTable_asks
    {m n J attempts : ℕ} [NeZero m] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {m} ℚ K] {ζ : K} {F : IntermediateField ℚ K} [IsTotallyReal F]
    {θ : Basis (Fin (n+1)) ℚ F} {T : Fin (n+1) → Fin (n+1) → Fin (n+1) → ℚ}
    (root : IsPrimitiveRoot ζ m) (B : Basis (Fin (n+1)) ℤ (𝓞 F)) (hB : ∀ i, (B i : F) = θ i)
    (hT : IsMultiplicationTable θ T) (one : Fin (n+1) → ℚ) (hOne : θ.equivFun.symm one = 1)
    (U : LatData F (Fin 2)) (x : WrittenLattice (n+1) 2) (hx : IsEncodingOf θ x U.lat)
    (v₀ : Place F) (ans : AllowedAnswers SamplingAndCoins) :
    (binaryDetTable m J attempts T one x).Asks ans (OnInstance (n+1)) := by
  unfold binaryDetTable
  apply Alg.Asks.mapTry
  intro k _
  unfold binaryDetTrial
  exact ((binaryDeterminant_spec root B hB hT one hOne U x hx v₀ k ans).1.asks.tries).bind
    (fun _ _ => .step)

end SubexponentialFiltration
