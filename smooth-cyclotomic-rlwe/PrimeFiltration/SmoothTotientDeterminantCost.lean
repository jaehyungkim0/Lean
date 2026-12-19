import PrimeFiltration.SmoothTotientDeterminantDescent
import PrimeFiltration.SmoothTotientRankOneTotalFeas

namespace PrimeFiltration
open QL QL.P01 OneField Module NumberField Matrix RankOne

set_option maxHeartbeats 1800000 in
/-- The written determinant descent is feasible with bounded
Gaussian-oracle answers, with the degree and conductor charged by value. -/
theorem smoothDeterminantDescent_feas {Γ : Ctx} {p n d k : Γ.ι → ℕ} (cs : ℕ)
    {K : Γ.ι → Type} [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    [∀ i, NeZero (p i)] [∀ i, IsCyclotomicExtension {p i} ℚ (K i)] {ζ : ∀ i, K i}
    {F : ∀ i, IntermediateField ℚ (K i)} [∀ i, IsTotallyReal (F i)]
    {θ : ∀ i, Basis (Fin (n i+1)) ℚ (F i)}
    {T : ∀ i, Fin (n i+1) → Fin (n i+1) → Fin (n i+1) → ℚ}
    {x : ∀ i, WrittenLattice (n i+1) (d i)} {U : ∀ i, LatData (F i) (Fin (d i))}
    (hz : ∀ i, IsPrimitiveRoot (ζ i) (p i))
    (B : ∀ i, Basis (Fin (n i+1)) ℤ (𝓞 (F i))) (hB : ∀ i j, (B i j : F i) = θ i j)
    (short : ∀ i (v : Place (F i)) j, |v (θ i j)| ≤ (p i : ℝ))
    (hTable : ∀ i, IsMultiplicationTable (θ i) (T i)) (one : ∀ i, Fin (n i+1) → ℚ)
    (hOne : ∀ i, (θ i).equivFun.symm (one i) = 1)
    (v₀ : ∀ i, Place (F i)) (enc : ∀ i, IsEncodingOf (θ i) (x i) (U i).lat)
    (hd : ∀ i, 0 < d i) (hp : PolyU Γ p) (hn : PolyU Γ n) (hdU : PolyU Γ d) (hx : Poly Γ x)
    (hT : Poly Γ T) (ho : Poly Γ one) (hk : PolyU Γ k) :
    Feas Γ (fun _ => baseAns cs) fun i =>
      smoothDeterminantDescent (p i) (T i) (one i) (x i) (k i) := by
  let J i := periodSeedDepth (p i) (n i+1)
  let y₀ i := writtenDeterminantUniform (T i) (x i)
  let y i := tablePoweredDeterminant (T i) (one i) (x i) (k i)
  let H i := (θ i).equivFun.symm ((y i).2 0 0)
  let I₀ i := ∏ j, (U i).ideal j
  let I i := I₀ i ^ k i
  let seed i := smoothDeterminantSeed (p i) (T i) (one i) (x i) (k i * 2^J i)
  have nonzero (i) : I i ≠ 0 := pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun j _ => (U i).ne j)
  have raw (i) := (primePowerDeterminantUniform_spec (hTable i) (B i) (hB i) (x i) (U i) (enc i) (hd i) (v₀ i)).1
  have powSpec (i) := tableWriteLinePower_spec (hTable i) (one i) (hOne i) (B i) (hB i) (y₀ i) (I₀ i) (raw i) (k i)
  have hbasis (i) : Submodule.span ℤ (Set.range (idealVector (θ i) (y i) 0)) =
      (I i : Submodule (𝓞 (F i)) (F i)).restrictScalars ℤ := (powSpec i).1
  let H₀ i := (θ i).equivFun.symm ((y₀ i).2 0 0)
  have hpw (i) : H i = H₀ i ^ k i := (powSpec i).2
  have pos₀ (i) (v : Place (F i)) : 0 < v (H₀ i) := by
    have det : H₀ i = (U i).T.det :=
      (primePowerDeterminantUniform_spec (hTable i) (B i) (hB i) (x i) (U i) (enc i) (hd i) (v₀ i)).2
    rw [det, RingHom.map_det]
    exact ((U i).pos v).det_pos
  have pos (i) (v : Place (F i)) : 0 < v (H i) := by
    rw [hpw, map_pow]
    exact pow_pos (pos₀ i v) _
  have nU := hn.un_succ
  have hJ : PolyU Γ J := periodSeedDepth_poly hp.toPoly nU.toPoly
  have hPower : PolyU Γ fun i => 2^J i := by
    refine PolyU.of_le ((Poly.const 2).nat_pow hJ)
      ((Poly.un_const 2).un_mul (nU.un_add ((Poly.un_const 2).un_mul hp))) ?_
    intro i
    exact (periodSeedDepth_spec (p i) (n i+1) (NeZero.pos (p i))).2
  have hseed : Poly Γ seed := smoothDeterminantSeed_poly hn hdU (hk.un_mul hPower) hp.toPoly hT ho hx fun i =>
    smoothDeterminantSeed_pos (hTable i) (one i) (hOne i) (B i) (hB i) (v₀ i) (x i) (U i) (enc i) (hd i) _
  have hY := tablePoweredDeterminant_poly nU hdU hk hT ho hx
  have initial (i) : PeriodPowerMajorized (θ i) (I i) (H i) (pos i) (2^J i) (seed i) := by
    let l := 2^J i
    let power := k i * l
    let W := ((U i).weyl (power • Shape.ω (d i) (d i))).lat.reindex (uniformDeterminantCoordinate (d i) power)
    let M := powerLine (I i) (H i) (pos i) l
    obtain ⟨posOrig, eq⟩ := primePowerDeterminantUniform_weyl (hTable i) (B i) (hB i) (x i) (U i) (enc i) (hd i) (v₀ i) power
    have equality : W = M := by
      refine eq.trans ?_
      unfold M powerLine
      simp only [hpw, I, power, pow_mul]
      rfl
    obtain ⟨φint,seedPos,seedMajor,_⟩ :=
      smoothDeterminantSeed_spec (hz i) (B i) (hB i) (hTable i) (one i) (hOne i) (v₀ i) (x i) (U i) (enc i) (hd i) power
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
  exact smoothRankOneChain_totalFeas cs hz B hB short hTable one hOne nonzero hbasis pos initial
    hp.toPoly nU hJ hPower hY hseed hT ho

end PrimeFiltration
