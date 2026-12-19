import PrimeFiltration.RankOneScaleDescent

namespace PrimeFiltration.RankOne
open QL QL.P01 NumberField Matrix Module

private def readPeriodLineRows {n : ℕ} (x : WrittenLattice n 1) : Matrix (Fin n) (Fin n) ℚ :=
  fun i j => (x.1 0).2 i j / (x.1 0).1

private theorem readPeriodLineRows_poly {Γ : Ctx} {n : Γ.ι → ℕ}
    {x : ∀ i, WrittenLattice (n i) 1} (hn : PolyEnum Γ fun i => Fin (n i)) (hx : Poly Γ x) :
    Poly Γ fun i => readPeriodLineRows (x i) := by
  apply Poly.lam hn
  apply Poly.lam hn.weaken
  simp only [readPeriodLineRows]
  poly

/-- Prepare a rank-four determinant Weyl line at the specified exponent. -/
noncomputable def writtenPoweredDeterminant {n : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (x : WrittenLattice n 4) (k : ℕ) : WrittenLattice n 1 :=
  periodWriteLinePower T (periodWrittenDeterminant T x) k

theorem writtenPoweredDeterminant_poly {Γ : Ctx} {n k : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ} {x : ∀ i, WrittenLattice (n i) 4}
    (hn : PolyU Γ n) (hk : PolyU Γ k) (hT : Poly Γ T) (hx : Poly Γ x) :
    Poly Γ fun i => writtenPoweredDeterminant (T i) (x i) (k i) :=
  periodWriteLinePower_poly hn hk hT (periodWrittenDeterminant_poly hn hT hx)

variable {p n : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ F} {A : Fin n → Finset (ZMod p)}

/-- The powered writing presents the actual Weyl carrier and form. -/
theorem writtenPoweredDeterminant_spec (hz : IsPrimitiveRoot ζ p)
    (pres : IsPeriodPresentation ζ F θ A) (size : ∀ i, (A i).card = finrank F K)
    (v₀ : Place F) (x : WrittenLattice n 4) (U : LatData F (Fin 4))
    (hx : IsEncodingOf θ x U.lat) (k : ℕ) :
    let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
    let y := writtenPoweredDeterminant T x k
    let W := (U.weyl (k • Shape.ω 4 4)).lat.reindex (determinantCoordinate k)
    (∀ v, v ∈ W.carrierModule ↔ ∀ i,
      v i ∈ Submodule.span ℤ (Set.range fun j => θ.equivFun.symm (readPeriodLineRows y j))) ∧
    W.metric.Over (formMatrix (θ.equivFun.symm (y.2 0 0))) ∧ W.rank = 1 := by
  let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
  let y₀ := periodWrittenDeterminant T x
  let y := writtenPoweredDeterminant T x k
  let I := ∏ i, U.ideal i
  let H := θ.equivFun.symm (y₀.2 0 0)
  let W := (U.weyl (k • Shape.ω 4 4)).lat.reindex (determinantCoordinate k)
  obtain ⟨ideal, _⟩ := periodWrittenDeterminant_spec hz pres size v₀ x U hx
  obtain ⟨pos, W_eq⟩ := periodWrittenDeterminant_weyl hz pres size v₀ x U hx k
  obtain ⟨rows, gram⟩ := periodWriteLinePower_spec hz pres size y₀ I ideal k
  change Submodule.span ℤ (Set.range (idealVector θ y 0)) =
    ((I^k : FractionalIdealOf F) : Submodule (RingOfIntegers F) F).restrictScalars ℤ at rows
  change (∀ v, v ∈ W.carrierModule ↔ _) ∧ W.metric.Over _ ∧ W.rank = 1
  change W = powerLine I H pos k at W_eq
  rw [W_eq]
  have ne : I ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => U.ne i
  refine ⟨?_, ?_, power_rank I ne H pos k⟩
  · intro v
    change v ∈ directSumOfIdeals (fun _ : Fin 1 => I^k) ↔ _
    rw [mem_directSumOfIdeals]
    change (∀ i, v i ∈ I^k) ↔ ∀ i, v i ∈ Submodule.span ℤ (Set.range (idealVector θ y 0))
    rw [rows]
    rfl
  · intro v
    apply Matrix.ext
    intro i j
    change v (H^k) = v (θ.equivFun.symm (y.2 0 0))
    exact congrArg v gram.symm

section Seed

variable {m : ℕ} {θ' : Basis (Fin (m+1)) ℚ F} {A' : Fin (m+1) → Finset (ZMod p)} [IsTotallyReal F]

/-- Determinant seed at a requested tensor exponent. -/
noncomputable def writtenDeterminantSeed (p : ℕ)
    (T : Fin (m+1) → Fin (m+1) → Fin (m+1) → ℚ) (x : WrittenLattice (m+1) 4) (k : ℕ) :
    (Fin (m+1) → ℚ) × ℚ :=
  let L := writtenPoweredDeterminant T x k
  periodLineSeed p T (L.2 0 0) (readPeriodLineRows L)

theorem writtenDeterminantSeed_poly {Γ : Ctx} {m k p : Γ.ι → ℕ}
    {T : ∀ i, Fin (m i+1) → Fin (m i+1) → Fin (m i+1) → ℚ}
    {x : ∀ i, WrittenLattice (m i+1) 4}
    (hm : PolyU Γ m) (hk : PolyU Γ k) (hp : Poly Γ p) (hT : Poly Γ T) (hx : Poly Γ x)
    (pos : ∀ i, let y := writtenPoweredDeterminant (T i) (x i) (k i)
      (periodLineGram (T i) (y.2 0 0) (readPeriodLineRows y)).PosDef) :
    Poly Γ fun i => writtenDeterminantSeed (p i) (T i) (x i) (k i) := by
  have nn := hm.un_succ
  have hx := writtenPoweredDeterminant_poly nn hk hT hx
  have hh := (hx.snd.app (Poly.const 0)).app (Poly.const 0)
  exact periodLineSeed_poly hm hp hT hh (readPeriodLineRows_poly (PolyEnum.fin nn) hx) pos

theorem writtenDeterminantSeed_pos (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ F θ' A')
    (size : ∀ i, (A' i).card = finrank F K)
    (v₀ : Place F) (x : WrittenLattice (m+1) 4) (U : LatData F (Fin 4))
    (hx : IsEncodingOf θ' x U.lat) (k : ℕ) :
    let T := periodMultiplicationTable p (fun i => (A' i).image ZMod.val)
    let y := writtenPoweredDeterminant T x k
    (periodLineGram T (y.2 0 0) (readPeriodLineRows y)).PosDef := by
  let T := periodMultiplicationTable p (fun i => (A' i).image ZMod.val)
  let y := writtenPoweredDeterminant T x k
  let W := (U.weyl (k • Shape.ω 4 4)).lat.reindex (determinantCoordinate k)
  obtain ⟨carrier, metric, rank⟩ := writtenPoweredDeterminant_spec hz pres size v₀ x U hx k
  exact periodLineGram_pos hz pres size (y.2 0 0) (readPeriodLineRows y) W carrier metric rank

/-- The seed is an integral form on the actual Weyl line, with a placewise
scale bounded in terms of the original lattice degree and the exponent. -/
theorem writtenDeterminantSeed_spec (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ F θ' A')
    (size : ∀ i, (A' i).card = finrank F K)
    (v₀ : Place F) (x : WrittenLattice (m+1) 4) (U : LatData F (Fin 4))
    (hx : IsEncodingOf θ' x U.lat) (k : ℕ) :
    let T := periodMultiplicationTable p (fun i => (A' i).image ZMod.val)
    let ans := writtenDeterminantSeed p T x k
    let W := (U.weyl (k • Shape.ω 4 4)).lat.reindex (determinantCoordinate k)
    let φ := formMatrix (θ'.equivFun.symm ans.1)
    W.IsIntegralForm φ ∧ 0 < ans.2 ∧
      (∀ v : Place F, W.IsAtMostAt v (φ.map v) ((ans.2 : ℝ) • W.metric.gram v)) ∧
        Real.log (ans.2 : ℝ) ≤ 2*(k*U.lat.deg) + (m+1 : ℕ)*Real.log 2 + 2*Real.log p := by
  let T := periodMultiplicationTable p (fun i => (A' i).image ZMod.val)
  let y := writtenPoweredDeterminant T x k
  let W := (U.weyl (k • Shape.ω 4 4)).lat.reindex (determinantCoordinate k)
  obtain ⟨carrier, metric, rank⟩ := writtenPoweredDeterminant_spec hz pres size v₀ x U hx k
  have deg : W.deg = k * U.lat.deg := by
    dsimp only [W]
    rw [((U.weyl (k • Shape.ω 4 4)).lat.rk_deg_reindex (determinantCoordinate k)).2, U.deg_weyl_top]
  have seed := periodLineSeed_spec hz pres size (y.2 0 0) (readPeriodLineRows y) W carrier metric rank
  dsimp only at seed
  rw [deg] at seed
  exact seed

end Seed
end PrimeFiltration.RankOne
