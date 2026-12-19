import PrimeFiltration.SmoothTotientImprovementDrawEvent
import PrimeFiltration.SmoothTotientNoLine
import PrimeFiltration.TableSamplerTail
import PrimeFiltration.PeriodImprovementLineTransfer

namespace PrimeFiltration

open QL QL.P01 QL.Shape QL.Square QL.Descent Matrix NumberField Module OneField
open scoped ENNReal

variable {p n r u δ g j Θ : ℕ} [NeZero p] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {E : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ E}
    {T : Fin n → Fin n → Fin n → ℚ} [IsTotallyReal E] [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]

set_option maxHeartbeats 3100000 in
theorem smoothImprovementDraw_noLine (hz : IsPrimitiveRoot ζ p)
    (B : Basis (Fin n) ℤ (𝓞 E)) (hB : ∀ i, (B i : E) = θ i)
    (short : ∀ v : Place E, ∑ j, |v (θ j)| ≤ (n*p : ℝ))
    (hT : IsMultiplicationTable θ T) (one : Fin n → ℚ) (hOne : θ.equivFun.symm one = 1)
    (x : WrittenLattice n δ) (U : LatData E (Fin δ)) (hx : IsEncodingOf θ x U.lat)
    (v₀ : Place E) (hg : g ∈ Set.Ioo 0 δ) (hj : 2 ≤ j)
    (e : Fin r ≃ SST ((2*j) • ω δ g)) (f : Fin u ≃ SST (j • ω δ g))
    (q G : WrittenCovariance (n := n) (r := r)) (χ : Fin r → Fin n → ℚ)
    {s : ℚ} (hs : 0 < s) (hΘ : 0 < Θ)
    (large : 2048*((n*p^2 : ℕ) : ℝ)*(finrank ℚ E : ℝ)^2 ≤ 9 * (Θ : ℝ))
    (tailBudget : let C := calculus U hg j
      2^(2*C.t) * Real.log (80*(finrank ℚ E : ℝ)*C.nZ) *
        (128*((n*p^2 : ℕ) : ℝ)*(finrank ℚ E : ℝ)^2) ≤ Θ)
    (quadric : PeriodQuadricResult (calculus U hg j) Θ (periodQuadricLevel Θ s) (periodQuadricCenterScale Θ s)
      (fun t => θ.equivFun.symm (χ (e.symm t))) (decodeTableauForm θ e q) (decodeTableauForm θ e G))
    (pol : IsPow2 (Θ : ℚ)) (Θlarge : 264 ≤ Θ)
    (budget : (17/2)*(4*Real.sqrt (n : ℝ))^2*(p : ℝ)*Real.exp (-2*periodImprovementKappa Θ)*
      periodImprovementCountBound (n*p) (finrank ℚ E) Θ ≤ 1/8)
    (noLine : let C := calculus U hg j
      ∀ X : C.L.Saturated, moduleRank X.1 = 1 →
      (Metric.ofE _ (periodImprovementLinePositive hΘ hs quadric)).degree X.1 ≤ 0) :
    (smoothImprovementDraw p Θ T one x e f s q G χ).prob gauss
      (fun o => ∀ S ∈ o, ∃ L, (writtenImprovementPlaneRead θ Θ pol S.2.2).IsLine L) ≤ 5/16 := by
  classical
  let C := calculus U hg j
  let scale := n*p^2
  have dim : finrank ℚ E = n := by simpa using finrank_eq_card_basis θ
  have npos : 0 < n := dim ▸ finrank_pos
  have scalePos : 0 < scale := Nat.mul_pos npos (pow_pos (NeZero.pos p) _)
  let G₀ := decodeTableauForm θ e G
  let q₀ := decodeTableauForm θ e q
  let χ₀ := fun i => θ.equivFun.symm (χ (e.symm i))
  let P := primePowerShearBase scale G₀
  let W := primePowerShearWidth scale G₀ χ₀
  let Q (ξ : SST ((2*j) • ω δ g) → E) :=
    writtenImprovementPlaneRead θ Θ pol (θ.equivFun (ξ ⬝ᵥ axis P χ₀))
  let rawBad (ξ : SST ((2*j) • ω δ g) → E) :=
    ∃ L : (Q ξ).lat.Saturated, moduleRank L.1 = 1 ∧
      periodImprovementKappa Θ ≤ (Q ξ).lat.metric.degree L.1
  let valid := valid_calculus U hg j hj
  obtain ⟨nz, _, _, _, wPos, _⟩ := primePowerQuadricShear_valid valid scalePos hΘ hs large quadric
  let : C.L.toHermitianLattice.Full := C.L.full
  have rare (b : Fin (r*n) → SST ((2*j) • ω δ g) → E)
      (basis : IsZBasis (sharpMod C.L.carrierModule) b) :
      (primePowerInstOn scale b (q₀+sqf χ₀) W 0 true).law.prob {y | rawBad (ofCoordsOn b y)} ≤ 1/8 := by
    have law := primePowerInstOn_law (M := C.L.toHermitianLattice) basis scale (q₀+sqf χ₀)
      wPos 0 true {ξ | rawBad ξ}
    refine law.trans_le ?_
    have center : (fun v : Place E => atPlace v (0 : SST ((2*j) • ω δ g) → E)) = 0 := by
      funext v
      exact map_zero (atPlace v)
    rw [center]
    exact smoothImprovementNoLine_pr_at (θ := θ) hz n dim valid Θlarge pol hs
      large (by simpa only [dim] using budget) quadric noLine
  have pTrace : (P.map v₀).PosDef := by
    rw [primePowerShearBase_map]
    exact (quadric.trace.pos v₀).smul (by have := scalePos; have := finrank_pos (R := ℚ) (M := E); positivity)
  have dotOne : χ₀ ⬝ᵥ axis P χ₀ = 1 := periodAxisDot v₀ pTrace nz
  have transfer (S : WrittenImprovementSample n r)
      (ξ : SST ((2*j) • ω δ g) → E) (a : E) (int : IsIntegral ℤ a)
      (near : TotLe (((2/3 : ℚ) : E) • RankTwo.gram ((Θ^11 : ℕ) : ℚ)
        ((ξ-a • χ₀) ⬝ᵥ axis P χ₀))
        (RankTwo.gram ((Θ^11 : ℕ) : ℚ) (θ.equivFun.symm S.2.2)))
      (bad : ∃ L, (writtenImprovementPlaneRead θ Θ pol S.2.2).IsLine L) : rawBad ξ := by
    obtain ⟨L,hL⟩ := bad
    let plane := writtenImprovementPlaneRead θ Θ pol S.2.2
    let t := (ξ-a • χ₀) ⬝ᵥ axis P χ₀
    let z := ξ ⬝ᵥ axis P χ₀
    have shift : z = t + a := by
      dsimp [z,t]
      rw [sub_dotProduct, smul_dotProduct, dotOne, smul_eq_mul, mul_one, sub_add_cancel]
    have qEq : Q ξ = {plane with t := z} :=
      congrArg (fun t => {plane with t := t}) (θ.equivFun.symm_apply_apply z)
    have kEq : plane.kappa - Real.log (3/2)/2 = periodImprovementKappa Θ := by
      change Real.log (((Θ^4 : ℕ) : ℚ) : ℝ)/2 - Real.log (3/2)/2 = _
      rw [Rat.cast_natCast, Nat.cast_pow, periodImprovementKappa]
      ring
    change ∃ L : (Q ξ).lat.Saturated, moduleRank L.1 = 1 ∧
      periodImprovementKappa Θ ≤ (Q ξ).lat.metric.degree L.1
    rw [qEq, ← kEq]
    exact periodRoundedLine_hasOriginalLine plane int shift near hL
  apply (smoothImprovementDraw_event hz B hB short hT one hOne x U hx v₀ hg hj e f q G χ hs
    hΘ large tailBudget quadric _ rawBad (1/8) rare (fun S ξ a ha _ near bad => transfer S ξ a ha near bad)).trans
  norm_num [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 16)]

set_option maxHeartbeats 3100000 in
theorem smoothImprovementDraw_vanish (hz : IsPrimitiveRoot ζ p)
    (B : Basis (Fin n) ℤ (𝓞 E)) (hB : ∀ i, (B i : E) = θ i)
    (short : ∀ v : Place E, ∑ j, |v (θ j)| ≤ (n*p : ℝ))
    (hT : IsMultiplicationTable θ T) (one : Fin n → ℚ) (hOne : θ.equivFun.symm one = 1)
    (x : WrittenLattice n δ) (U : LatData E (Fin δ)) (hx : IsEncodingOf θ x U.lat)
    (v₀ : Place E) (hg : g ∈ Set.Ioo 0 δ) (hj : 2 ≤ j)
    (e : Fin r ≃ SST ((2*j) • ω δ g)) (f : Fin u ≃ SST (j • ω δ g))
    (q G : WrittenCovariance (n := n) (r := r)) (χ : Fin r → Fin n → ℚ)
    {s : ℚ} (hs : 0 < s) (hΘ : 0 < Θ)
    (large : 2048*((n*p^2 : ℕ) : ℝ)*(finrank ℚ E : ℝ)^2 ≤ 9 * (Θ : ℝ))
    (tailBudget : let C := calculus U hg j
      2^(2*C.t) * Real.log (80*(finrank ℚ E : ℝ)*C.nZ) *
        (128*((n*p^2 : ℕ) : ℝ)*(finrank ℚ E : ℝ)^2) ≤ Θ)
    (quadric : PeriodQuadricResult (calculus U hg j) Θ (periodQuadricLevel Θ s) (periodQuadricCenterScale Θ s)
      (fun t => θ.equivFun.symm (χ (e.symm t))) (decodeTableauForm θ e q) (decodeTableauForm θ e G))
    {y : SST ((2*j) • ω δ g) → E} (ne : y ≠ 0)
    (kernel : (fun i => θ.equivFun.symm (χ (e.symm i))) ⬝ᵥ y = 0) :
    (smoothImprovementDraw p Θ T one x e f s q G χ).prob gauss
      (fun o => ∀ S ∈ o, (fun i => θ.equivFun.symm (S.1 (e.symm i))) ⬝ᵥ y = 0) ≤ 15/16 := by
  classical
  let C := calculus U hg j
  let scale := n*p^2
  have dim : finrank ℚ E = n := by simpa using finrank_eq_card_basis θ
  have npos : 0 < n := dim ▸ finrank_pos
  have scalePos : 0 < scale := Nat.mul_pos npos (pow_pos (NeZero.pos p) _)
  let χ₀ := fun i => θ.equivFun.symm (χ (e.symm i))
  let G₀ := decodeTableauForm θ e G
  let q₀ := decodeTableauForm θ e q
  let W := primePowerShearWidth scale G₀ χ₀
  let valid := valid_calculus U hg j hj
  obtain ⟨_, _, int, pos, width, trace⟩ := primePowerQuadricShear_valid valid scalePos hΘ hs large quadric
  let : C.L.toHermitianLattice.Full := C.L.full
  have trace' : ∑ v : Place E, ((W.map v)⁻¹ * (q₀+sqf χ₀).map v).trace ≤
      1/(2^6*(scale : ℝ)) := by
    have scaleR : (0 : ℝ) < (scale : ℝ) := Nat.cast_pos.2 scalePos
    refine trace.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have rare (b : Fin (r*n) → SST ((2*j) • ω δ g) → E)
      (basis : IsZBasis (sharpMod C.L.carrierModule) b) :
      (primePowerInstOn scale b (q₀+sqf χ₀) W 0 true).law.prob {z | ofCoordsOn b z ⬝ᵥ y = 0} ≤ 3/4 :=
    tableInstOn_vanish (M := C.L.toHermitianLattice) (NeZero.pos p)
      (fun _ hx => cyclotomic_smul_mem_of_mem_sharpMod hz E hx) npos
      (by rw [← dim]; exact degree_mul_normalizedTrace_integral E)
      int pos width trace' basis true ne
  have h := smoothImprovementDraw_event hz B hB short hT one hOne x U hx v₀ hg hj e f q G χ hs
    hΘ large tailBudget quadric (fun S => (fun i => θ.equivFun.symm (S.1 (e.symm i))) ⬝ᵥ y = 0)
    (fun ξ => ξ ⬝ᵥ y = 0) (3/4) rare (by
      dsimp only
      intro S ξ a _ reduced _ bad
      change (fun i => θ.equivFun.symm (S.1 (e.symm i))) ⬝ᵥ y = 0 at bad
      rw [reduced, sub_dotProduct, smul_dotProduct, kernel, smul_zero, sub_zero] at bad
      exact bad)
  exact h.trans (by norm_num [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 16)])

end PrimeFiltration
