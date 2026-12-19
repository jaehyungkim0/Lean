import SubexponentialFiltration.WeakPlaneStageCost
import SubexponentialFiltration.WeakScheduleCompile
import SubexponentialFiltration.WeakPlaneChildSize

namespace SubexponentialFiltration

open QL QL.P01 QL.RankTwo PrimeFiltration OneField Matrix Module NumberField

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5800000 in
theorem scheduledPlaneBody_feas {Γ : Ctx} {m n N k level : Γ.ι → ℕ}
    (cs : ℕ) [∀ i, NeZero (m i)]
    {K : Γ.ι → Type} [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    [∀ i, IsCyclotomicExtension {m i} ℚ (K i)] {ζ : ∀ i, K i}
    {F : ∀ i, IntermediateField ℚ (K i)} [∀ i, IsTotallyReal (F i)]
    {θ : ∀ i, Basis (Fin (n i+1)) ℚ (F i)}
    {T : ∀ i, Fin (n i+1) → Fin (n i+1) → Fin (n i+1) → ℚ} {one : ∀ i, Fin (n i+1) → ℚ}
    (root : ∀ i, IsPrimitiveRoot (ζ i) (m i))
    (B : ∀ i, Basis (Fin (n i+1)) ℤ (𝓞 (F i))) (hB : ∀ i a, (B i a : F i) = θ i a)
    {D₀ : ∀ i, Matrix (Fin ((root i).powerBasis ℚ).dim) (Fin (n i+1)) ℚ}
    (cols : ∀ i a, (D₀ i).col a = ((root i).powerBasis ℚ).basis.equivFun ((B i a : F i) : K i))
    (short : ∀ i (v : Place (F i)) a, |v (B i a : F i)| ≤ m i)
    (table : ∀ i, IsMultiplicationTable (θ i) (T i)) (unit : ∀ i, (θ i).equivFun.symm (one i) = 1)
    (U : ∀ i, LatData (F i) (Fin 2)) {x : ∀ i, WrittenLattice (n i+1) 2}
    (enc : ∀ i, IsEncodingOf (θ i) (x i) (U i).lat) (v₀ : ∀ i, Place (F i))
    {X : Γ.ι → ℚ} (hX : ∀ i, 1 ≤ X i) (degree : ∀ i, (U i).lat.deg ≤ 0)
    (ambient : ∀ i, 2 ≤ N i)
    (levelLt : ∀ i, level i < weakQualityDepth (N i) (n i+1) (m i) (k i) weakGainExponent)
    (hm : PolyU Γ m) (hn : PolyU Γ n) (hN : PolyU Γ N) (hk : Poly Γ k) (hj : PolyU Γ level)
    (hDim : PolyU Γ fun i => ((root i).powerBasis ℚ).dim)
    (hD₀ : Poly Γ D₀) (hT : Poly Γ T) (ho : Poly Γ one) (hx : Poly Γ x) (hXp : Poly Γ X) :
    let A i := weakQualityAt (N i) (n i+1) (m i) (k i)
    Feas Γ (fun i => (baseAns cs).add (certifiedPlaneAnswers (θ i) (T i) (A i (level i)))) fun i =>
      weakPlaneBody (m i) (gainLastIndex (N i) weakGainExponent) (gainDyadicBase (N i)^weakGainExponent)
        (A i) (D₀ i) (T i) (one i) (level i) (x i,X i) := by
  intro A
  have schedule (i : Γ.ι) := weakQualityDepth_bounds (n := n i+1) (m := m i) (k := k i)
    (ambient i) weakGainExponent_pos
  unfold weakPlaneBody
  refine Feas.tries (Poly.un_const 2) ?_
  exact weakPlaneStage_certified_feas cs root B hB cols short table unit U enc v₀
    (fun i => (schedule i).1) (fun i => (schedule i).2.1) (fun i => (schedule i).2.2.1)
    (fun i => ((schedule i).2.2.2.2 _ (levelLt i)).1)
    (fun i => weakQualityAt_pow (N i) (n i+1) (m i) (k i) (level i)) degree hX
    hm hn (gainLastIndex_polyU weakGainExponent hN) hDim hD₀ hT ho hx
    (weakQuality_poly hN.toPoly hn.un_succ hm.toPoly hk hj)
    ((gainDyadicBase_polyU hN).un_pow weakGainExponent).toPoly hXp
    (weakQuality_poly hN.toPoly hn.un_succ hm.toPoly hk hj.un_succ).rat_natCast

def ValidGeneralPlane {n : ℕ} {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    (θ : Basis (Fin n) ℚ F) (q : GeneralPlaneRequest n) : Prop :=
  1 ≤ q.2 ∧ ∃ U : LatData F (Fin 2), IsEncodingOf θ q.1 U.lat ∧ U.lat.deg ≤ 0

theorem binaryShearInputs_valid {m n J A : ℕ} {w : WrittenShearQuery n}
    (hm : 0 < m) (hn : 0 < n) (pow : IsPow2 (A : ℚ)) (h : BinaryShearInputs m J A w) : ValidShear w := by
  obtain ⟨j,_,_,aspect,cutoff,_⟩ := h
  obtain ⟨a, ha⟩ := pow
  obtain ⟨b,hb⟩ := (binaryAspectMultiplier_spec (show 1 ≤ 2*j by omega)).1
  have ⟨cutPow,cutOne,_,_⟩ := stageChildCutoff_spec hm hn
  refine ⟨?_,cutoff.symm ▸ cutPow,cutoff.symm ▸ (by exact_mod_cast cutOne : (1 : ℚ) ≤ stageChildCutoff m n)⟩
  refine ⟨a+b,?_⟩
  rw [aspect, Nat.cast_mul, Rat.cast_mul, ha, hb, zpow_add₀ (by norm_num)]

theorem weakPlaneChild_valid {m n J A : ℕ}
    {K : Type} [Field K] [NumberField K] {F : IntermediateField ℚ K} [IsTotallyReal F]
    {θ : Basis (Fin n) ℚ F} {T : Fin n → Fin n → Fin n → ℚ}
    (table : IsMultiplicationTable θ T) (B : Basis (Fin n) ℤ (𝓞 F)) (hB : ∀ i, (B i : F) = θ i)
    (one : Fin n → ℚ) (unit : θ.equivFun.symm one = 1)
    (hm : 0 < m) (hn : 0 < n) (pow : IsPow2 (A : ℚ)) {parent q : GeneralPlaneRequest n}
    (valid : ValidGeneralPlane θ parent) (called : WeakPlaneChild m J A T one parent q) :
    ValidGeneralPlane θ q := by
  rcases called with rfl | ⟨w,h,rfl⟩
  · exact valid
  · have hw := binaryShearInputs_valid hm hn pow h
    let plane := decodeShear θ w hw
    exact ⟨hw.2.2,plane.data,decodeShear_freePlane table B hB one unit w hw,(deg_plane plane.r_pos plane.t).le⟩

end SubexponentialFiltration
