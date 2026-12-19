import SubexponentialFiltration.SeedSplitSpec
import SubexponentialFiltration.SeedBudget
import SubexponentialFiltration.ClassicalSeedCost

namespace SubexponentialFiltration

open QL QL.P01 PrimeFiltration OneField RankOne Matrix Module NumberField

theorem splitProductRound_asks {m n tries : ℕ} [NeZero m] [SphereFacts]
    {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {m} ℚ K]
    {ζ : K} {F : IntermediateField ℚ K} [IsTotallyReal F]
    {θ : Basis (Fin (n+1)) ℚ F} {T : Fin (n+1) → Fin (n+1) → Fin (n+1) → ℚ}
    (root : IsPrimitiveRoot ζ m) (B : Basis (Fin (n+1)) ℤ (𝓞 F)) (hB : ∀ i, (B i : F) = θ i)
    (table : IsMultiplicationTable θ T) (one : Fin (n+1) → ℚ) (unit : θ.equivFun.symm one = 1)
    (y : WrittenLattice (n+1) 2) (U : LatData F (Fin 2)) (enc : IsEncodingOf θ y U.lat)
    (v₀ : Place F) (center : Fin (n+1) → ℚ)
    (diag : U.T = diagonal ![θ.equivFun.symm (y.2 0 0),θ.equivFun.symm (y.2 1 1)])
    (ans : AllowedAnswers SamplingAndCoins) :
    (splitProductRound m tries T one y center).Asks ans (OnInstance (n+1)) := by
  obtain ⟨N,gt⟩ := exists_nat_gt (Real.exp U.lat.deg)
  have bound : Real.exp U.lat.deg ≤ ((N : ℚ) : ℝ) := by exact_mod_cast gt.le
  let tol : ℚ := (seedRoundAllowance (n+1) m : ℚ)*N
  exact (splitProductRound_spec (tries := tries) root B hB table one unit y U enc v₀ center diag
    (rho := tol) (fun hs log => seedRoundTolerance_le (Nat.succ_pos n) (NeZero.pos m) hs bound log) ans).1.asks

theorem seedSplitRound_asks {m n tries : ℕ} [NeZero m] [SphereFacts]
    {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {m} ℚ K]
    {ζ : K} {F : IntermediateField ℚ K} [IsTotallyReal F]
    {θ : Basis (Fin (n+1)) ℚ F} {T : Fin (n+1) → Fin (n+1) → Fin (n+1) → ℚ}
    (root : IsPrimitiveRoot ζ m) (B : Basis (Fin (n+1)) ℤ (𝓞 F)) (hB : ∀ i, (B i : F) = θ i)
    (table : IsMultiplicationTable θ T) (one : Fin (n+1) → ℚ) (unit : θ.equivFun.symm one = 1)
    (x : WrittenLattice (n+1) 2) (U : LatData F (Fin 2)) (enc : IsEncodingOf θ x U.lat)
    (v₀ : Place F) (sigma : ℚ) (ans : AllowedAnswers SamplingAndCoins) :
    (seedSplitRound m tries T one x sigma).Asks ans (OnInstance (n+1)) := by
  let gw := x.2 0 0
  let hw := seedQuotientMetric T x
  let e (i : Fin 2) := if i = 0 then gw else hw
  obtain ⟨_,_,_,gp,hp⟩ := seedMetric_spec table x U enc v₀
  have pos (i : Fin 2) (v : Place F) : 0 < v (θ.equivFun.symm (e i)) := by
    fin_cases i
    · exact gp v
    · exact hp v
  have localRound (i j : Fin 2) (c : Fin (n+1) → ℚ) :=
    splitProductRound_asks (tries := tries) root B hB table one unit
      (scalarProductInput x i j (e i) (e j))
      (seedProductData U i j _ _ (pos i) (pos j))
      (seedProductData_encoding enc i j (e i) (e j) (pos i) (pos j)).1 v₀ c
      (seedProductData_encoding enc i j (e i) (e j) (pos i) (pos j)).2 ans
  unfold seedSplitRound
  exact (localRound 0 0 _).andThen (fun _ _ => (localRound 0 1 _).andThen
    (fun _ _ => (localRound 1 1 _).andThen (fun _ _ => .step)))

theorem classicalPlaneSeed_asks {m n k tries : ℕ} [NeZero m] [SphereFacts]
    {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {m} ℚ K]
    {ζ : K} {F : IntermediateField ℚ K} [IsTotallyReal F]
    {θ : Basis (Fin (n+1)) ℚ F} {T : Fin (n+1) → Fin (n+1) → Fin (n+1) → ℚ}
    (root : IsPrimitiveRoot ζ m) (B : Basis (Fin (n+1)) ℤ (𝓞 F)) (hB : ∀ i, (B i : F) = θ i)
    (table : IsMultiplicationTable θ T) (one : Fin (n+1) → ℚ) (unit : θ.equivFun.symm one = 1)
    (x : WrittenLattice (n+1) 2) (U : LatData F (Fin 2)) (enc : IsEncodingOf θ x U.lat)
    (v₀ : Place F) (A X : ℚ) (ans : AllowedAnswers SamplingAndCoins) :
    (classicalPlaneSeed m k tries T one A (x,X)).Asks ans (OnInstance (n+1)) := by
  let G := classicalPlaneVector k T (periodParentRows x) x.2
  obtain ⟨rows,coords⟩ := writtenParentRows_basis x enc
  have degF : finrank ℚ F = n+1 := by rw [finrank_eq_card_basis θ,Fintype.card_fin]
  have dim : 2*(n+1) = 2*finrank ℚ F := by rw [degF]
  have nonzero := (classicalPlaneVector_spec_of_dim (k := k) root table U.lat U.lat.rk_fin
    dim rows (periodParentRows x) (fun i a => (coords i a).symm) x.2 enc.2.2).2.1
  obtain ⟨_,V,_,hR,_⟩ := planeSplit_spec table B hB one unit x U.lat enc G nonzero
  rw [classicalPlaneSeed_eq_fromVector]
  unfold seedFromVector
  exact (seedSplitRound_asks root B hB table one unit _ V hR v₀ _ ans).andThen (fun _ _ => .step)

end SubexponentialFiltration
