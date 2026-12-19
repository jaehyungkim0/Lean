import PrimeFiltration.PrimePowerWrittenShear
import PrimeFiltration.PrimePowerWeylSharpBasis
import PrimeFiltration.PrimePowerLatticeAnswer
import PrimeFiltration.PrimePowerShearRound
import PrimeFiltration.PeriodImprovementReductionSpec
import PrimeFiltration.PrimePowerQuadricShear
import PrimeFiltration.PeriodImprovementReindex
import PrimeFiltration.PeriodImprovementDrawTest
import PrimeFiltration.PrimePowerImprovementTail

namespace PrimeFiltration

open QL QL.P01 QL.Shape QL.Square QL.Descent Matrix Module NumberField OneField

/-- The written Gaussian instance uses the trace denominator from the
actual basis and the matching widened covariance. -/
noncomputable def primePowerImprovementQuery {n r δ g j : ℕ}
    (p : ℕ) (T : Fin n → Fin n → Fin n → ℚ) (x : WrittenLattice n δ)
    (e : Fin r ≃ SST ((2*j) • ω δ g)) (q G : WrittenCovariance (n := n) (r := r))
    (χ : Fin r → Fin n → ℚ) : QL.SamplingInstance :=
  let scale := primePowerWrittenTraceDenominator T * p^2
  let Z := writtenSharpLatticeBasis (writtenSharpLatticeRows T (primePowerSharpRows T)
    (primePowerWrittenWeylLattice T x ((2*j) • ω δ g) e))
  let shear := primePowerWrittenShear scale T q G χ
  primePowerLatticeSampler scale T Z shear.1 shear.2.1 0 true

/-- The returned trace coordinates are decoded in the same basis as the
query. The shear mesh depends on the ambient conductor. -/
noncomputable def primePowerImprovementDrawOutput {n r u D : ℕ} (m : ℕ) (R : ℚ)
    (T : Fin n → Fin n → Fin n → ℚ) (Z : Fin D → Fin r → Fin n → ℚ)
    (L : Fin u → Fin u → Fin r → ℚ) (cap : WrittenCovariance (n := n) (r := u))
    (χ axis : Fin r → Fin n → ℚ) (y : Fin D → ℤ) : Option (WrittenImprovementSample n r) := by
  classical
  exact
    let x := primePowerLatticeAnswer T Z y
    let reduced := writtenImprovementReduction m R T χ axis x
    if periodRoundingAccept T L cap 0 reduced.2.1 then some reduced else none

noncomputable def primePowerImprovementDraw {n r u δ g j : ℕ} [Part3.Apps] [Pow2Rule]
    (p m Θ : ℕ) (T : Fin n → Fin n → Fin n → ℚ) (x : WrittenLattice n δ)
    (e : Fin r ≃ SST ((2*j) • ω δ g)) (f : Fin u ≃ SST (j • ω δ g))
    (s : ℚ) (q G : WrittenCovariance (n := n) (r := r)) (χ : Fin r → Fin n → ℚ) :
    Alg SamplingAndCoins (Option (WrittenImprovementSample n r)) :=
  let scale := primePowerWrittenTraceDenominator T * p^2
  let Z := writtenSharpLatticeBasis (writtenSharpLatticeRows T (primePowerSharpRows T)
    (primePowerWrittenWeylLattice T x ((2*j) • ω δ g) e))
  let axis := (primePowerWrittenShear scale T q G χ).2.2
  let H := primePowerWrittenWeylMetric T x.2 (j • ω δ g) f
  let cap := ((Θ : ℚ) * periodQuadricRoot Θ s) • H
  (sample (primePowerImprovementQuery p T x e q G χ)).bind fun y =>
    Alg.step [] (primePowerImprovementDrawOutput m (Θ^11 : ℕ) T Z (rationalTableauFlagLift e f) cap χ axis y)

/-- Lattice reduction along the flag functional is integral, preserves
the projected vector, and rounds the parent shear with the required
two-sided metric comparison. -/
theorem primePowerImprovementReduction_spec {m n r : ℕ} [NeZero m]
    {K : Type} [Field K] [NumberField K] {E : IntermediateField ℚ K}
    {z : K} {θ : Basis (Fin n) ℚ E} {A : Fin n → Finset (ZMod m)}
    {T : Fin n → Fin n → Fin n → ℚ} (hT : IsMultiplicationTable θ T)
    (root : IsPrimitiveRoot z m) (pres : IsPrimePowerPeriodPresentation z E θ A)
    (B : Basis (Fin n) ℤ (𝓞 E)) (hB : ∀ i, (B i : E) = θ i)
    {P : Matrix (Fin r) (Fin r) E} {v : Place E} (pos : (P.map v).PosDef)
    (χ u ξ : Fin r → Fin n → ℚ)
    (nz : (fun i => θ.equivFun.symm (χ i)) ≠ 0)
    (hu : (fun i => θ.equivFun.symm (u i)) = axis P (fun i => θ.equivFun.symm (χ i)))
    {R : ℕ} (hR : 0 < R) :
    let out := writtenImprovementReduction m (R : ℚ) T χ u ξ
    let chi := fun i => θ.equivFun.symm (χ i)
    let sample := fun i => θ.equivFun.symm (ξ i)
    let reduced := fun i => θ.equivFun.symm (out.1 i)
    let t := reduced ⬝ᵥ axis P chi
    let rounded := θ.equivFun.symm out.2.2
    (∃ z : E, IsIntegral ℤ z ∧ reduced = sample - z • chi) ∧
      (fun i => θ.equivFun.symm (out.2.1 i)) = circ P chi sample ∧
      circ P chi reduced = circ P chi sample ∧
      TotLe (((2/3 : ℚ) : E) • RankTwo.gram (R : ℚ) t) (RankTwo.gram (R : ℚ) rounded) ∧
      TotLe (RankTwo.gram (R : ℚ) rounded) (((3/2 : ℚ) : E) • RankTwo.gram (R : ℚ) t) := by
  intro out chi sample reduced t rounded
  let τ := periodDotProduct T ξ u
  let w (a : Fin n) : ℚ := periodShearInteger τ a
  let z := θ.equivFun.symm w
  have τeq : θ.equivFun.symm τ = sample ⬝ᵥ axis P chi :=
    (decode_periodDotProduct_of_table hT ξ u).trans (congrArg _ hu)
  have sub (c : Fin n → ℚ) : (fun i =>
      θ.equivFun.symm ((ξ - periodWrittenFieldScale T c χ) i)) =
      sample - (θ.equivFun.symm c) • chi := by
    funext i
    change θ.equivFun.symm (ξ i - periodProduct T c (χ i)) = _
    rw [map_sub, decode_periodProduct_of_table hT]
    rfl
  have red : reduced = sample - z • chi := sub w
  have projected : (fun i => θ.equivFun.symm (out.2.1 i)) = circ P chi sample := by
    change (fun i => θ.equivFun.symm ((ξ - periodWrittenFieldScale T τ χ) i)) = _
    rw [sub, τeq]
    rfl
  have tEq : t = θ.equivFun.symm (τ-w) := by
    change reduced ⬝ᵥ axis P chi = _
    rw [red, sub_dotProduct, smul_dotProduct, periodAxisDot v pos nz, smul_eq_mul,
      mul_one, map_sub, τeq]
  have invariance : circ P chi reduced = circ P chi sample := by
    have rt : reduced ⬝ᵥ axis P chi = sample ⬝ᵥ axis P chi - z := by
      change t = _
      rw [tEq, map_sub, τeq]
    unfold circ
    rw [rt, red, sub_smul]
    abel
  have integral : IsIntegral ℤ z := by
    apply (primePowerCoordinateDenominators_eq_one B hB w).mp
    intro k
    exact Rat.den_intCast _
  refine ⟨⟨z, integral, red⟩, projected, invariance, ?_⟩
  rw [tEq]
  exact primePowerShearRound_spec root pres hR (τ-w)

theorem primePowerShearWidth_reindex {E I J : Type} [Field E] [NumberField E]
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] (e : J ≃ I)
    (scale : ℕ) (G : Matrix I I E) (χ : I → E) :
    primePowerShearWidth scale (G.submatrix e e) (χ ∘ e) =
      (primePowerShearWidth scale G χ).submatrix e e := by
  change stretch ((primePowerShearBase scale G).submatrix e e) (χ ∘ e)
    (primePowerShearVariance scale (finrank ℚ E) : E) = _
  unfold primePowerShearWidth stretch
  rw [periodAxisVal_reindex]
  rfl

theorem primePowerInstOn_zero_unreindex {D : ℕ} {E I J : Type} [Field E] [NumberField E]
    [Fintype I] [Fintype J] (e : J ≃ I) (scale : ℕ)
    (P A : Matrix I I E) (b : Fin D → J → E) (eighth : Bool) :
    primePowerInstOn scale b (P.submatrix e e) (A.submatrix e e) 0 eighth =
      primePowerInstOn scale (fun j => b j ∘ e.symm) P A 0 eighth := by
  unfold primePowerInstOn
  rw [periodTrGram_unreindex, periodTrGram_unreindex]
  congr 1
  funext i
  simp only [trVal, zero_dotProduct]

set_option maxHeartbeats 2300000 in
theorem primePowerImprovementQuery_valid {p a n δ r g j Θ : ℕ} [hp : Fact p.Prime]
    {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {p ^ (a+1)} ℚ K] {ζ : K}
    {E : IntermediateField ℚ K} [IsTotallyReal E] [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]
    {θ : Basis (Fin n) ℚ E}
    {T : Fin n → Fin n → Fin n → ℚ} (hT : IsMultiplicationTable θ T)
    (root : IsPrimitiveRoot ζ (p ^ (a+1))) (odd : 2 < p)
    (traceData : PrimePowerRealTraceData p a θ)
    (B : Basis (Fin n) ℤ (𝓞 E)) (hB : ∀ i, (B i : E) = θ i)
    (x : WrittenLattice n δ) (U : LatData E (Fin δ)) (hx : IsEncodingOf θ x U.lat)
    (v₀ : Place E) (hg : g ∈ Set.Ioo 0 δ) (hj : 2 ≤ j)
    (e : Fin r ≃ SST ((2*j) • ω δ g))
    (q G : WrittenCovariance (n := n) (r := r)) (χ : Fin r → Fin n → ℚ)
    {s : ℚ} (hs : 0 < s) (hΘ : 0 < Θ)
    (large : 2048*((primePowerWrittenTraceDenominator T*p^2 : ℕ) : ℝ)*
      (finrank ℚ E : ℝ)^2 ≤ 9 * (Θ : ℝ))
    (quadric : PeriodQuadricResult (calculus U hg j) Θ (periodQuadricLevel Θ s) (periodQuadricCenterScale Θ s)
      (fun t => θ.equivFun.symm (χ (e.symm t))) (decodeTableauForm θ e q) (decodeTableauForm θ e G)) :
    let scale := primePowerWrittenTraceDenominator T*p^2
    let J := primePowerImprovementQuery p T x e q G χ
    let Z := writtenSharpLatticeBasis (writtenSharpLatticeRows T (primePowerSharpRows T)
      (primePowerWrittenWeylLattice T x ((2*j) • ω δ g) e))
    let b := fun a u => θ.equivFun.symm (Z a (e.symm u))
    let χ₀ := fun u => θ.equivFun.symm (χ (e.symm u))
    let q₀ := decodeTableauForm θ e q
    let G₀ := decodeTableauForm θ e G
    J.Valid ∧ J.D = r*n ∧ ((J.SR⁻¹ * J.bR).trace ≤ 1/2^6) ∧
      J = primePowerInstOn scale b (q₀ + sqf χ₀) (primePowerShearWidth scale G₀ χ₀) 0 true ∧
      IsZBasis (sharpMod (calculus U hg j).L.carrierModule) b := by
  let scale := primePowerWrittenTraceDenominator T*p^2
  let C := calculus U hg j
  let S := reindexNLat C.L e
  let χ₀ := fun t => θ.equivFun.symm (χ (e.symm t))
  let q₀ := decodeTableauForm θ e q
  let G₀ := decodeTableauForm θ e G
  let Z := writtenSharpLatticeBasis (writtenSharpLatticeRows T (primePowerSharpRows T)
    (primePowerWrittenWeylLattice T x ((2*j) • ω δ g) e))
  let H := q₀ + sqf χ₀
  let Φ := primePowerShearWidth scale G₀ χ₀
  let J := primePowerImprovementQuery p T x e q G χ
  have : S.toHermitianLattice.Full := S.full
  have clear := primePowerTraceDenominator_spec traceData B hB
  rw [← primePowerWrittenTraceDenominator_eq hT traceData] at clear
  have scalePos : 0 < scale := Nat.mul_pos clear.1 (pow_pos hp.out.pos _)
  obtain ⟨nz, _, int, pos, width, trace⟩ := primePowerQuadricShear_valid (valid_calculus U hg j hj)
    scalePos hΘ hs large quadric
  have hzBasis : IsZBasis (sharpMod S.carrierModule) (fun a b => θ.equivFun.symm (Z a b)) :=
    primePowerWeylSharpBasis_decode hT B hB x U hx _ e
  have qEq : q.map θ.equivFun.symm = q₀.submatrix e e := by
    apply Matrix.ext
    intro a b
    simp only [q₀, decodeTableauForm, Matrix.map_apply, Matrix.submatrix_apply, e.symm_apply_apply]
  have gEq : G.map θ.equivFun.symm = G₀.submatrix e e := by
    apply Matrix.ext
    intro a b
    simp only [G₀, decodeTableauForm, Matrix.map_apply, Matrix.submatrix_apply, e.symm_apply_apply]
  have cEq : (fun a => θ.equivFun.symm (χ a)) = χ₀ ∘ e := by
    funext a
    simp only [χ₀, Function.comp_apply, e.symm_apply_apply]
  have gPos : ((G.map θ.equivFun.symm).map v₀).PosDef := by
    rw [gEq]
    exact (quadric.trace.pos v₀).submatrix e.injective
  have cNe : (fun a => θ.equivFun.symm (χ a)) ≠ 0 := by
    rw [cEq]
    intro eq
    apply nz
    funext a
    have h := congrFun eq (e.symm a)
    change χ₀ (e (e.symm a)) = 0 at h
    rwa [e.apply_symm_apply] at h
  let data := primePowerWrittenShear scale T q G χ
  obtain ⟨formEq, widthEq, _⟩ := primePowerWrittenShear_eq hT scalePos (primePowerUnitRow_eq hT traceData) q G χ v₀ gPos cNe
  change data.1.map θ.equivFun.symm = _ at formEq
  change data.2.1.map θ.equivFun.symm = _ at widthEq
  rw [qEq, cEq] at formEq
  rw [gEq, cEq, primePowerShearWidth_reindex] at widthEq
  have normalized : J = primePowerInstOn scale (fun a b => θ.equivFun.symm (Z a b)) (H.submatrix e e)
      (Φ.submatrix e e) 0 true := by
    dsimp only [J, primePowerImprovementQuery]
    rw [primePowerLatticeSampler_eq hT]
    change primePowerInstOn scale (fun a b => θ.equivFun.symm (Z a b)) (data.1.map θ.equivFun.symm)
      (data.2.1.map θ.equivFun.symm) (fun _ => θ.equivFun.symm 0) true = _
    simp only [map_zero]
    rw [formEq, widthEq]
    rfl
  have hTrace : ∑ v : Place E, ((((Φ.submatrix e e).map v)⁻¹ * (H.submatrix e e).map v).trace) ≤
        1/(2^6*(scale : ℝ)) := by
    simp only [periodReindexTrace]
    refine trace.trans ?_
    have scaleR : (0 : ℝ) < scale := by exact_mod_cast scalePos
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have valid := valid_primePowerInstOn (by omega) root clear.1 clear.2.2 (periodReindexIntegral C.L e int)
    (fun v => (pos v).submatrix e.injective) (fun v => (width v).submatrix e.injective)
    hTrace hzBasis 0 true
  dsimp only at valid
  refine ⟨?_, rfl, ?_, normalized.trans (primePowerInstOn_zero_unreindex e scale H Φ _ true), ?_⟩
  · change J.Valid
    rw [normalized]
    exact valid.1
  · change ((J.SR⁻¹ * J.bR).trace ≤ 1/2^6)
    rw [normalized]
    exact valid.2.2
  · exact periodSharpBasis_unreindex C.L e hzBasis

private theorem primePowerAbsLe_iff {n r : ℕ} {F : Type} [Field F] [NumberField F]
    [IsTotallyReal F] {θ : Basis (Fin n) ℚ F} {T : Fin n → Fin n → Fin n → ℚ}
    (hT : IsMultiplicationTable θ T) (B cap : Matrix (Fin r) (Fin r) (Fin n → ℚ)) :
    periodAbsLe T B cap ↔ AbsLe (B.map θ.equivFun.symm) (cap.map θ.equivFun.symm) := by
  unfold periodAbsLe AbsLe TotLe
  have check (x : Matrix (Fin r) (Fin r) (Fin n → ℚ)) :
      (periodTraceGram T x).PosSemidef ↔ ∀ v : Place F, ((x.map θ.equivFun.symm).map v).PosSemidef :=
    periodTraceGram_psd_of_table hT x
  rw [check (cap - B), check (cap + B)]
  have minus (v : Place F) :
      ((cap - B).map θ.equivFun.symm).map v =
        (cap.map θ.equivFun.symm).map v - (B.map θ.equivFun.symm).map v := by
    ext i j
    simp only [Matrix.map_apply, Matrix.sub_apply, map_sub]
  have plus (v : Place F) :
      ((cap + B).map θ.equivFun.symm).map v =
        (cap.map θ.equivFun.symm).map v - (-(B.map θ.equivFun.symm)).map v := by
    ext i j
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, map_add,
      map_neg, sub_neg_eq_add]
  simp only [minus, plus, Matrix.le_iff]

theorem primePowerRoundingAccept_iff {n r k : ℕ} {F : Type} [Field F] [NumberField F]
    [IsTotallyReal F] {θ : Basis (Fin n) ℚ F} {T : Fin n → Fin n → Fin n → ℚ}
    (hT : IsMultiplicationTable θ T)
    (L : Fin k → Fin k → Fin r → ℚ) (cap : Matrix (Fin k) (Fin k) (Fin n → ℚ))
    (c x : Fin r → Fin n → ℚ) (lift : (Fin r → F) →ₗ[F] Matrix (Fin k) (Fin k) F)
    (formula : ∀ u a b, (lift u) a b = ∑ j, (L a b j : F) * u j) :
    periodRoundingAccept T L cap c x ↔
      AbsLe (lift (fun j => θ.equivFun.symm (x j) - θ.equivFun.symm (c j)))
        (cap.map θ.equivFun.symm) := by
  change periodAbsLe T (periodRoundingLift L (x-c)) cap ↔ _
  have test := primePowerAbsLe_iff hT (periodRoundingLift L (x-c)) cap
  rw [test, decode_periodRoundingLift]
  have eq : (of fun a b => ∑ j, (L a b j : F) * θ.equivFun.symm ((x-c) j)) =
      lift (fun j => θ.equivFun.symm (x j) - θ.equivFun.symm (c j)) := by
    ext a b
    simp only [formula, of_apply, Pi.sub_apply, map_sub]
  rw [eq]

set_option maxHeartbeats 1000000 in
theorem primePowerImprovementDrawTest_iff {n r u δ g j : ℕ} {E : Type} [Field E] [NumberField E]
    [IsTotallyReal E] [Part3.Apps] [Pow2Rule]
    {θ : Basis (Fin n) ℚ E} {T : Fin n → Fin n → Fin n → ℚ}
    (hT : IsMultiplicationTable θ T)
    (hOne : θ.equivFun.symm (fun i => (primePowerUnitRow T i : ℚ)) = 1)
    (x : WrittenLattice n δ) (U : LatData E (Fin δ)) (hx : IsEncodingOf θ x U.lat)
    (v₀ : Place E) (hg : g ∈ Set.Ioo 0 δ)
    (e : Fin r ≃ SST ((2*j) • ω δ g)) (f : Fin u ≃ SST (j • ω δ g))
    (ρ : ℚ) (ξ : Fin r → Fin n → ℚ) :
    let C := calculus U hg j
    let H := primePowerWrittenWeylMetric T x.2 (j • ω δ g) f
    periodRoundingAccept T (rationalTableauFlagLift e f) (ρ • H) 0 ξ ↔
      AbsLe (C.lift₀ (fun i => θ.equivFun.symm (ξ (e.symm i)))) ((ρ : E) • C.L'.T) := by
  intro C H
  have metric : H.map θ.equivFun.symm = C.L'.T.submatrix f f := by
    have eq := primePowerWrittenWeylMetric_eq hT hOne x.2 (j • ω δ g) f
    rw [primePowerLatDataMetric_eq x U hx v₀] at eq
    exact eq
  have cap : ((ρ • H).map θ.equivFun.symm) = ((ρ : E) • C.L'.T).submatrix f f := by
    apply Matrix.ext
    intro a b
    change θ.equivFun.symm (ρ • H a b) = (ρ : E) * C.L'.T (f a) (f b)
    rw [map_smul, Rat.smul_def]
    exact congrArg _ (congrFun₂ metric a b)
  have test := primePowerRoundingAccept_iff hT (rationalTableauFlagLift e f)
    (ρ • H) 0 ξ _ (rationalTableauFlagLift_eq U hg e f)
  simp only [Pi.zero_apply, map_zero, sub_zero, cap] at test
  exact test.trans (periodAbsLe_submatrix_iff f _ _)

end PrimeFiltration
