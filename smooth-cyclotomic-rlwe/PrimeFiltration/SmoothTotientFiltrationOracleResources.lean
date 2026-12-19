import PrimeFiltration.SmoothTotientExactAssemblyCost
import PrimeFiltration.SmoothTotientSchedulerApproximationCost

namespace PrimeFiltration

open QL QL.P01 QL.Shape QL.Approx QL.Boot Matrix Module NumberField OneField
open scoped ENNReal

set_option maxHeartbeats 5500000 in
theorem smoothHigherRankOracleFiltration_resources {Γ : Ctx} {cap p n δ : Γ.ι → ℕ} [∀ i, NeZero (p i)]
    (cs power : ℕ) {K : Γ.ι → Type} [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    [∀ i, IsCyclotomicExtension {p i} ℚ (K i)]
    {ζ : ∀ i, K i} {F : ∀ i, IntermediateField ℚ (K i)} [∀ i, IsTotallyReal (F i)]
    {U : ∀ i, LatData (F i) (Fin (δ i))}
    {x : ∀ i, WrittenLattice (n i+1) (δ i)}
    {planeScale : Γ.ι → ℚ} {laws : ∀ i, Laws (writtenPlaneSig (n i+1))} {failure : Γ.ι → ℝ}
    (hz : ∀ i, IsPrimitiveRoot (ζ i) (p i))
    (B₀ : ∀ i, Basis (Fin (n i+1)) ℤ (𝓞 (F i)))
    {C : ∀ i, Matrix (Fin ((hz i).powerBasis ℚ).dim) (Fin (n i+1)) ℤ}
    (cols : ∀ i j, ∑ k, (C i k j : K i) * (ζ i)^k.val = ((B₀ i j : F i) : K i))
    (short : ∀ i (v : Place (F i)) j, |v (B₀ i j : F i)| ≤ (p i : ℝ)) (degree : ∀ i, n i+1 ≤ p i)
    {T : ∀ i, Fin (n i+1) → Fin (n i+1) → Fin (n i+1) → ℚ}
    (hT : ∀ i, IsMultiplicationTable ((B₀ i).localizationLocalization ℚ (nonZeroDivisors ℤ) (F i)) (T i))
    (enc : ∀ i, IsEncodingOf ((B₀ i).localizationLocalization ℚ (nonZeroDivisors ℤ) (F i)) (x i) (U i).lat)
    (v₀ : ∀ i, Place (F i))
    (ok : ∀ i, ParOk (primePowerCalibration (cap i) (p i) (n i+1), δ i, periodExactTolerance (n i+1)))
    (space : Roomy Γ δ fun i => (setting (ok i)).D)
    (hc : PolyU Γ cap) (hp : PolyU Γ p) (hn : PolyU Γ n) (hδ : PolyU Γ δ)
    (large : ∀ i, 2 ≤ p i)
    (matrixRoom : PBd Γ fun i => (leastCyclotomicSplitPrime (p i))^(δ i*δ i))
    (hC : Poly Γ C) (hDim : PolyU Γ fun i => ((hz i).powerBasis ℚ).dim)
    (hTable : Poly Γ T) (hx : Poly Γ x)
    (hScale : Poly Γ planeScale)
    (lo : ∀ i, 1 ≤ planeScale i)
    (hi : ∀ i, planeScale i ≤ primePowerCallTheta (cap i) (p i) (n i+1) (δ i) (periodExactTolerance (n i+1)))
    (plane : ∀ i t, ∀ μ ∈ laws i
      (writtenImprovementPlaneQuery (primePowerCallTheta (cap i) (p i) (n i+1) (δ i) (periodExactTolerance (n i+1))) t),
      μ.prob {a | ¬WrittenPlaneReply.Correct ((B₀ i).localizationLocalization ℚ (nonZeroDivisors ℤ) (F i)) (primePowerCallTheta (cap i) (p i) (n i+1) (δ i) (periodExactTolerance (n i+1)))
        (primePowerCallTheta_pow (ok i)) (planeScale i) t a} ≤ failure i)
    (accurate : ∀ i, failure i ≤ 1/32) :
    let θ i := (B₀ i).localizationLocalization ℚ (nonZeroDivisors ℤ) (F i)
    let code i := smoothHigherRankOracleFiltration (ok i) (θ i) (T i) (C i) (planeScale i) (x i)
    Feas Γ (fun i => (baseAns cs).add (writtenPlaneAnswers (n i+1) power)) code ∧
      ∃ E, PBd Γ E ∧ ∀ i, (code i).events (gauss.add (laws i)) ≤ (E i : ℝ≥0∞) := by
  classical
  intro θ program
  let sp i := leastCyclotomicSplitPrime (p i)
  let one i := tableUnit (T i)
  let Q i := tableWrittenResidueLattice (smoothModificationRows (p i) (fun j => ⌊one i j⌋) (C i)) (T i) (x i)
  let a i := (baseAns cs).add (writtenPlaneAnswers (n i+1) power)
  let approx i := smoothSchedulerApproximation (θ := θ i) (ok i) (T i)
    ((C i).map (Int.cast : ℤ → ℚ)) (one i) (planeScale i)
  have hn' := hn.un_succ
  let : ∀ i, Fact (sp i).Prime := fun i => ⟨(leastCyclotomicSplitPrime_spec (p i)).1⟩
  let : ∀ i, NeZero (sp i) := fun i => ⟨(leastCyclotomicSplitPrime_spec (p i)).1.ne_zero⟩
  have same (i) (j) : (B₀ i j : F i) = θ i j := (Basis.localizationLocalization_apply ..).symm
  have unit (i) : (θ i).equivFun.symm (one i) = 1 := by
    unfold one
    rw [tableUnit_correct (hT i), LinearEquiv.symm_apply_apply]
  have coord (i) (z : 𝓞 (F i)) : (θ i).equivFun (z : F i) = fun j => (((B₀ i).equivFun z j : ℤ) : ℚ) := by
    apply (θ i).equivFun.symm.injective
    rw [LinearEquiv.symm_apply_apply, Basis.equivFun_symm_apply]
    conv_lhs => rw [← (B₀ i).equivFun.symm_apply_apply z, Basis.equivFun_symm_apply]
    simp [← same, Algebra.smul_def]
  have rounded (i) : (fun j => ⌊one i j⌋) = (B₀ i).equivFun 1 := by
    unfold one
    rw [tableUnit_correct (hT i), ← show ((1 : 𝓞 (F i)) : F i) = 1 from rfl, coord]
    funext j
    exact Int.floor_intCast _
  have data (i) := smoothModificationRows_span (hz i) (F i).val (B₀ i) (C i) (cols i)
  let f i := (data i).choose
  have surj (i) : Function.Surjective (f i) := (data i).choose_spec.1
  let q i := RingHom.ker (f i)
  let : ∀ i, (q i).IsMaximal := fun i => RingHom.ker_isMaximal_of_surjective (f i) (surj i)
  have hpq (i) : (sp i : 𝓞 (F i)) ∈ q i := by
    change f i (sp i : 𝓞 (F i)) = 0
    rw [map_natCast, ZMod.natCast_self]
  have kernel (i) : (Q i).map (periodReadTableau (θ i) (Equiv.refl (Fin (δ i)))) =
      (q i • (U i).lat.carrierModule).restrictScalars ℤ := by
    unfold Q
    rw [rounded]
    exact tableWrittenResidueLattice_map (hT i) (q i) _ (data i).choose_spec.2 (enc i)
  have ho : Poly Γ one := tableUnit_poly hn' hTable
  have hf : Poly Γ fun i j => ⌊one i j⌋ := Poly.lam (PolyEnum.fin hn') (ho.weaken.app Poly.var).rat_floor
  have rows := smoothModificationRows_poly hp large hn' hDim hf hC
  have hQ : Poly Γ Q := tableWrittenResidueLattice_poly hn' hδ rows hTable hx
  have finite (i) : (Q i).FG := Submodule.fg_span (Set.finite_range _)
  obtain ⟨D₀, splitBound⟩ := cyclotomic_splitPrime_polynomial
  have splitPoly : PolyU Γ sp := PolyU.of_bd (cyclotomic_splitPrime_poly hp large)
    ((hp.un_pow D₀).bd.of_le fun i => splitBound (p i) (large i))
  let lists i := periodModificationMatrices (sp i) (δ i)
  let Δ := Γ.ext (fun i => Matrix (Fin (δ i)) (Fin (δ i)) (ZMod (sp i))) fun i M => M ∈ lists i
  let R (u : Δ.ι) := tableModificationRecode (T u.1) (one u.1) (x u.1).2
    (tableWrittenModification (Q u.1) (T u.1) (x u.1) u.2.1)
  have recode : Poly Δ R := tableModificationRecode_from_input_poly (Γ := Δ) (q := fun u => q u.1)
    (fun u => B₀ u.1) (fun u => same u.1) (fun u => hpq u.1) (fun u => hT u.1)
    (fun u => enc u.1) (fun u => kernel u.1) hn'.weaken hδ.weaken ho.weaken hQ.weaken (fun u => finite u.1)
    hTable.weaken hx.weaken Poly.var
  have witness (u : Δ.ι) : ∃ V : LatData (F u.1) (Fin (δ u.1)), IsEncodingOf (θ u.1) (R u).2 V.lat := by
    let i := u.1
    have dec := tableWrittenModification_map (q i) (hT i) (B₀ i) (same i) (x i) (U i)
      (enc i) (Q i) (kernel i) u.2.1
    obtain ⟨_,V,_,cert⟩ := tableModificationRecode_spec (q i) (hpq i) (hT i) (B₀ i) (same i)
      (one i) (unit i) (U i) (x i) (enc i) _ _ dec (v₀ i)
    exact ⟨V,cert⟩
  have correction (i : Γ.ι) (j : Fin (n i+1)) : ((C i).map (Int.cast : ℤ → ℚ)).col j =
      ((hz i).powerBasis ℚ).basis.equivFun ((B₀ i j : F i) : K i) := by
    apply ((hz i).powerBasis ℚ).basis.equivFun.symm.injective
    rw [LinearEquiv.symm_apply_apply, Basis.equivFun_symm_apply, ← cols i j]
    apply Finset.sum_congr rfl
    intro k _
    change ((C i k j : ℤ) : ℚ) • ((hz i).powerBasis ℚ).basis k = _
    rw [PowerBasis.basis_eq_pow, IsPrimitiveRoot.powerBasis_gen ℚ (hz i), Algebra.smul_def]
    simp
  have small (i : Γ.ι) (v : Place (F i)) j : |v (θ i j)| ≤ (p i : ℝ) := (same i j) ▸ short i v j
  have cast : Poly (Γ.all fun _ => ℤ) (fun i => (i.2.1 : ℚ)) := Poly.var.rat_intCast
  have hD := hC.matrix_map (φ := fun _ (a : ℤ) => (a : ℚ)) cast
  have cert i := smoothSchedulerApproximation_abides (ok i) (hz i) (B₀ i) (same i)
    (small i) (degree i) ((C i).map (Int.cast : ℤ → ℚ)) (correction i) (hT i) (one i) (unit i)
    (v₀ i) (lo i) (hi i) (laws i) (failure i) (plane i) (accurate i) (a i)
  have each := smoothSchedulerApproximation_feas (Γ := Δ) cs power (fun u => hz u.1)
    (fun u => B₀ u.1) (fun u => same u.1) (fun u => correction u.1) (fun u => small u.1)
    (fun u => degree u.1) (fun u => hT u.1) (fun u => unit u.1) witness (fun u => v₀ u.1)
    (fun u => ok u.1) space.weaken hc.weaken hp.weaken hn.weaken hδ.weaken hD.weaken hDim.weaken
    hTable.weaken ho.weaken recode.snd hScale.weaken (fun u => lo u.1) (fun u => hi u.1)
    (fun u => plane u.1) (fun u => accurate u.1)
  refine ⟨smoothWithApproximation_feas hz (fun i => (F i).val) B₀ cols hT enc a
    (fun i => WrittenImprovementCalls _ _ (periodSchedulerSamplingRank (n i+1) (δ i) (setting (ok i)).D))
    approx hp large hn' hδ hDim hC hTable hx matrixRoom cert each,?_⟩
  obtain ⟨E,hE,localBound⟩ := smoothSchedulerApproximation_events_bounded (Γ := Δ) (fun u => hz u.1)
    (fun u => B₀ u.1) (fun u => same u.1) (fun u => correction u.1) (fun u => small u.1)
    (fun u => degree u.1) (fun u => hT u.1) (fun u => unit u.1) witness (fun u => v₀ u.1)
    (fun u => ok u.1) space.weaken hc.weaken hp.weaken hn.weaken hδ.weaken hTable.weaken recode.snd
    (fun u => lo u.1) (fun u => hi u.1) (fun u => plane u.1) (fun u => accurate u.1)
  have enumerated : Poly Γ lists := periodModificationMatrices_poly splitPoly hδ matrixRoom
  obtain ⟨S,hS,uniform⟩ := hE.of_ext (Small.mem enumerated)
  let budget i := (lists i).length * (S i + 1) + 1
  refine ⟨budget, (enumerated.un_length.bd.mul (hS.add (.const 1))).add (.const 1), fun i => ?_⟩
  let oracle := gauss.add (laws i)
  have per M (mem : M ∈ lists i) :
      ((approx i (R ⟨i,M,mem⟩).2).bind fun chain => Alg.step [] ((R ⟨i,M,mem⟩).1,chain)).events oracle ≤
        (S i : ℝ≥0∞) := by
    have work := (localBound ⟨i,M,mem⟩).trans (Nat.cast_le.2 (uniform i M mem))
    refine le_trans (Alg.wp_bind_le (r' := 0) (oracle.good 1) work (fun _ _ => le_rfl)) ?_
    rw [add_zero]
  have counted : (tableApproximationPackets (p := sp i) (T i) (one i) (Q i) (x i) (approx i)).events oracle ≤
      (budget i : ℝ≥0∞) := by
    unfold tableApproximationPackets
    simpa only [budget,Nat.cast_add,Nat.cast_mul,Nat.cast_one] using!
      (Alg.wp_mapA (L := oracle) (p := 1) (τ := 1) (T := (S i : ℝ≥0∞)) per)
  unfold program smoothHigherRankOracleFiltration smoothWithApproximation tableWithApproximation
  refine le_trans (Alg.wp_bind_le (r' := 0) (oracle.good 1) counted (fun _ _ => le_rfl)) ?_
  rw [add_zero]

end PrimeFiltration
