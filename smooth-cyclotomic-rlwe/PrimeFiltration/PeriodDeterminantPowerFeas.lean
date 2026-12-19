import PrimeFiltration.PeriodDeterminantPowerDescent
import PrimeFiltration.PeriodRankOneTotalFeas

namespace PrimeFiltration.RankOne
open QL QL.P01 OneField Module NumberField Matrix

set_option maxHeartbeats 1800000 in
/-- The written determinant descent is feasible with bounded
Gaussian-oracle answers, with the degree and conductor charged by value. -/
theorem writtenDeterminantPowerDescent_feas {Γ : Ctx} {p n d k : Γ.ι → ℕ} (cs : ℕ)
    {K : Γ.ι → Type} [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    [∀ i, Fact (p i).Prime] [∀ i, IsCyclotomicExtension {p i} ℚ (K i)] {ζ : ∀ i, K i}
    {F : ∀ i, IntermediateField ℚ (K i)} [∀ i, IsTotallyReal (F i)]
    {θ : ∀ i, Basis (Fin (n i+1)) ℚ (F i)} {A : ∀ i, Fin (n i+1) → Finset (ZMod (p i))}
    {x : ∀ i, WrittenLattice (n i+1) (d i)} {U : ∀ i, LatData (F i) (Fin (d i))}
    (hz : ∀ i, IsPrimitiveRoot (ζ i) (p i))
    (pres : ∀ i, IsPeriodPresentation (ζ i) (F i) (θ i) (A i))
    (size : ∀ i j, (A i j).card = finrank (F i) (K i))
    (realField : ∀ i (w : F i →+* ℂ), ∃ v : F i →+* ℝ, w = Complex.ofRealHom.comp v)
    (v₀ : ∀ i, Place (F i)) (enc : ∀ i, IsEncodingOf (θ i) (x i) (U i).lat)
    (hd : ∀ i, 0 < d i) (hp : PolyU Γ p) (hn : PolyU Γ n) (hdU : PolyU Γ d) (hx : Poly Γ x)
    (cells : Poly Γ fun i => writeCells (A i)) (hk : PolyU Γ k) :
    Feas Γ (fun _ => baseAns cs) fun i =>
      writtenDeterminantPowerDescent (p i) (periodMultiplicationTable (p i) (fun j => (A i j).image ZMod.val))
        (Matrix.of (periodSharpRows (p i) (n i+1) (writeCells (A i)))) (x i) (k i) := by
  let T i := periodMultiplicationTable (p i) (fun j => (A i j).image ZMod.val)
  let J i := periodSeedDepth (p i) (n i+1)
  let y₀ i := writtenDeterminantUniform (T i) (x i)
  let y i := writtenUniformPoweredDeterminant (T i) (x i) (k i)
  let H i := (θ i).equivFun.symm ((y i).2 0 0)
  let I₀ i := ∏ j, (U i).ideal j
  let I i := I₀ i ^ k i
  let seed i := writtenUniformDeterminantSeed (p i) (T i) (x i) (k i * 2^J i)
  have nonzero (i) : I i ≠ 0 := pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun j _ => (U i).ne j)
  have raw (i) := (writtenDeterminantUniform_spec (hz i) (pres i) (size i) (x i) (U i) (enc i) (hd i) (v₀ i)).1
  have powSpec (i) := periodWriteLinePower_spec (hz i) (pres i) (size i) (y₀ i) (I₀ i) (raw i) (k i)
  have hbasis (i) : Submodule.span ℤ (Set.range (idealVector (θ i) (y i) 0)) =
      (I i : Submodule (𝓞 (F i)) (F i)).restrictScalars ℤ := (powSpec i).1
  let H₀ i := (θ i).equivFun.symm ((y₀ i).2 0 0)
  have hpw (i) : H i = H₀ i ^ k i := (powSpec i).2
  have pos₀ (i) (v : Place (F i)) : 0 < v (H₀ i) := by
    have det : H₀ i = (U i).T.det :=
      (writtenDeterminantUniform_spec (hz i) (pres i) (size i) (x i) (U i) (enc i) (hd i) (v₀ i)).2
    rw [det, RingHom.map_det]
    exact ((U i).pos v).det_pos
  have pos (i) (v : Place (F i)) : 0 < v (H i) := by
    rw [hpw, map_pow]
    exact pow_pos (pos₀ i v) _
  have nU := hn.un_succ
  have hT : Poly Γ T := periodMultiplicationTable_poly hp.toPoly
    ((readPeriodCells_poly nU cells).congr fun i => readPeriodCells_write (A i))
  have hD : Poly Γ fun i => Matrix.of (periodSharpRows (p i) (n i+1) (writeCells (A i))) :=
    periodSharpRows_poly hp.toPoly nU cells
  have hJ : PolyU Γ J := periodSeedDepth_poly hp.toPoly nU.toPoly
  have hPower : PolyU Γ fun i => 2^J i := by
    refine PolyU.of_le ((Poly.const 2).nat_pow hJ)
      ((Poly.un_const 2).un_mul (nU.un_add ((Poly.un_const 2).un_mul hp))) ?_
    intro i
    exact (periodSeedDepth_spec (p i) (n i+1) (Fact.out : (p i).Prime).pos).2
  have hseed : Poly Γ seed := writtenUniformDeterminantSeed_poly hn hdU (hk.un_mul hPower) hp.toPoly hT hx fun i =>
    writtenUniformDeterminantSeed_pos (hz i) (pres i) (size i) (v₀ i) (x i) (U i) (enc i) (hd i) _
  have hY := writtenUniformPoweredDeterminant_poly nU hdU hk hT hx
  have initial (i) : PeriodPowerMajorized (θ i) (I i) (H i) (pos i) (2^J i) (seed i) := by
    let l := 2^J i
    let power := k i * l
    let W := ((U i).weyl (power • Shape.ω (d i) (d i))).lat.reindex (uniformDeterminantCoordinate (d i) power)
    let M := powerLine (I i) (H i) (pos i) l
    obtain ⟨posOrig, eq⟩ := writtenDeterminantUniform_weyl (hz i) (pres i) (size i) (x i) (U i) (enc i) (hd i) (v₀ i) power
    have equality : W = M := by
      refine eq.trans ?_
      unfold M powerLine
      simp only [hpw, I, power, pow_mul]
      rfl
    obtain ⟨φint,seedPos,seedMajor,_⟩ :=
      writtenUniformDeterminantSeed_spec (hz i) (pres i) (size i) (v₀ i) (x i) (U i) (enc i) (hd i) power
    have val : M.IsIntegralForm (formMatrix ((θ i).equivFun.symm (seed i).1)) := equality ▸ φint
    refine ⟨val,seedPos,?_⟩
    intro v
    have test := seedMajor v
    change W.IsAtMostAt v ((formMatrix ((θ i).equivFun.symm (seed i).1)).map v)
      (((seed i).2 : ℝ) • W.metric.gram v) at test
    rw [equality] at test
    have : M.Full := HermitianLattice.full_ofIdeals (fun _ => pow_ne_zero l (nonzero i)) _
    have mem : (fun _ : Fin 1 => (1 : ℝ)) ∈ M.spaceAt v := by
      rw [HermitianLattice.spaceAt_eq, HermitianLattice.fiber_eq_top]
      trivial
    simpa [formMatrix, dotProduct, mulVec, M, powerLine, HermitianLattice.ofIdeals, Metric.ofE, Metric.ofReal,
      smul_eq_mul] using test _ mem
  exact periodRankOneChain_totalFeas cs hz pres size realField nonzero hbasis pos initial
    hp.toPoly nU hJ hPower hY hseed hT hD

end PrimeFiltration.RankOne
