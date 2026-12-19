import PrimeFiltration.PeriodTowerLineWritten
import PrimeFiltration.PeriodTowerFormWritten
import PrimeFiltration.PeriodTowerBranchTest
import PrimeFiltration.PeriodImprovementTrialProb
import PrimeFiltration.PeriodRelativeBasis

namespace PrimeFiltration.OneField

open QL QL.P01 QL.Approx QL.RankTwo Matrix Module NumberField
open scoped MatrixOrder

variable {p n m d : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K}
    {F L : IntermediateField ℚ K} [IsTotallyReal F] [IsTotallyReal L]
    {α : Basis (Fin n) ℚ F} {β : Basis (Fin m) ℚ L}
    {A : Fin n → Finset (ZMod p)} {B : Fin m → Finset (ZMod p)}

/-- Resolve the two branches using the child's written term and form.
The value `none` handles a list without a positive-rank term. -/
noncomputable def periodTowerResolve (p : ℕ)
    (low : Fin n → Finset ℕ) (up : Fin m → Finset ℕ)
    (x : ℚ) (ids : Fin d → Fin m) (lattice : WrittenLattice n (2*d))
    (R H : Matrix (Fin (2*d)) (Fin (2*d)) (Fin n → ℚ))
    {U : HermitianLattice F (Fin (2*d))} (W : List (WrittenSaturated α U)) :
    Option (WrittenPlaneReply m) :=
  let T := periodMultiplicationTable p up
  let V := periodMultiplicationTable p low
  let E := periodInclusionMatrix p low up
  let rows := periodRelativeBlocks T E
  (periodTowerFirstTerm W).map fun Y =>
    if periodTowerHighTest p n x (writtenDegreePoint V lattice.2 Y.1) then
      .inr (periodTowerLineWrite T V (periodRelativeFrame rows ids) R Y.1)
    else
      .inl (periodTowerFormWrite T V E (periodRelativeFrameInv rows ids) (fun i => (up i).card) R H)

set_option maxHeartbeats 3300000 in
/-- The actual written reply is correct from the ending child certificate,
the terminal integral form and its scale bound. -/
theorem periodTowerResolve_spec (hz : IsPrimitiveRoot ζ p) (hp : 2 < p) (incl : F ≤ L)
    (hA : IsPeriodPresentation ζ F α A) (hB : IsPeriodPresentation ζ L β B)
    (sA : ∀ i, (A i).card = finrank F K) (sB : ∀ i, (B i).card = finrank L K)
    (Θ : ℕ) (pol : IsPow2 (Θ : ℚ)) (t : Fin m → ℚ)
    (ids : Fin d → Fin m) (lattice : WrittenLattice n (2*d))
    (dn : d ≤ periodTowerPrimeBound p)
    (R H : Matrix (Fin (2*d)) (Fin (2*d)) (Fin n → ℚ))
    (inj : Function.Injective (R.map α.equivFun.symm).mulVec)
    (U : LatData F (Fin (2*d))) (enc : IsEncodingOf α lattice U.lat)
    (W : List (WrittenSaturated α U.lat)) :
    letI : Algebra F L := (IntermediateField.inclusion incl).toRingHom.toAlgebra
    let q := writtenImprovementPlaneRead β Θ pol t
    ∀ (b : Basis (Fin d) F L), (∀ j, b j = β (ids j)) →
    let N := periodRelativeRestriction (periodRelativePlaneBasis b) q.lat q.gram (plane_over q.r_pos q.t)
    U.lat = N.pull (R.map α.equivFun.symm) inj →
    W.Pairwise (fun x y => x.rank < y.rank) →
    let C := chainOf WrittenSaturated.read W
    ⊥ ∈ C → ⊤ ∈ C → (∀ y ∈ W, U.lat.degree.IsTerm y.read) →
    (∀ g ≤ U.lat.degree.rk ⊤, U.lat.degree.polygon g ≤ U.lat.degree.polygonOf C g + 3/16) →
    ∀ a : ℚ, 0 < a →
    U.lat.IsIntegralForm (H.map α.equivFun.symm) →
    TotLe (((3/10*a : ℚ) : F) • U.T) (((2*d : ℕ) : F) • H.map α.equivFun.symm) →
    TotLe (((2*d : ℕ) : F) • H.map α.equivFun.symm) ((a : F) • U.T) →
    Real.log (a : ℝ) ≤ 2 * U.lat.polygonOf C 1 + 1 +
      4*theta0 (periodCalibration p n) + Const.boot.Cc * ((2*d : ℕ) : ℝ)^2 →
    ∃ answer, periodTowerResolve p (fun i => (A i).image ZMod.val) (fun i => (B i).image ZMod.val)
      q.x ids lattice R H W = some answer ∧
      WrittenPlaneReply.Correct β Θ pol (periodTowerQuality p (periodTowerPrimeBound p) : ℚ) t answer := by
  intro q b sel N eq ordered C bot top terms gap a apos integral low high scale
  let : Algebra F L := (IntermediateField.inclusion incl).toRingHom.toAlgebra
  let : IsScalarTower ℚ F L := IsScalarTower.of_algHom (IntermediateField.inclusion incl)
  let J := R.map α.equivFun.symm
  have degree : finrank F L = d := by rw [finrank_eq_card_basis b,Fintype.card_fin]
  have nd : finrank ℚ F = n := by rw [finrank_eq_card_basis α,Fintype.card_fin]
  have n0 : 0 < n := nd ▸ finrank_pos
  have d0 : 0 < d := degree ▸ finrank_pos
  have np : n ≤ p := by
    rw [← nd]
    exact (Nat.le_of_dvd (by omega) (periodRealDegree_dvd hp F)).trans (by omega)
  have nonzero : (⊥ : U.lat.Saturated) < ⊤ := by
    apply bot_lt_iff_ne_bot.2
    intro e
    have z := congrArg U.lat.degree.rk e
    rw [U.lat.degree_rk_top, U.lat.degree.rk_bot, U.lat.rk_eq_card, Fintype.card_fin] at z
    omega
  obtain ⟨Y,found,mem,ypos,first⟩ := periodTowerFirstTerm_spec W ordered top nonzero terms
  let T := periodMultiplicationTable p (fun i => (B i).image ZMod.val)
  let V := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
  let E := periodInclusionMatrix p (fun i => (A i).image ZMod.val) (fun i => (B i).image ZMod.val)
  let rows := periodRelativeBlocks T E
  let point := writtenDegreePoint V lattice.2 Y.1
  have test := periodTowerHighTest_spec hz hA sA U.lat lattice enc Y ypos (one_pos.trans_le q.one_le_x)
  change periodTowerHighTest p n q.x point = true ↔
    q.kappa + 4 * Real.log (2 * (p : ℝ)) < U.lat.degree.slope ⊥ Y.read at test
  have resolve : periodTowerResolve p (fun i => (A i).image ZMod.val) (fun i => (B i).image ZMod.val)
      q.x ids lattice R H W =
    some (if periodTowerHighTest p n q.x point then
        .inr (periodTowerLineWrite T V (periodRelativeFrame rows ids) R Y.1)
      else .inl (periodTowerFormWrite T V E (periodRelativeFrameInv rows ids) (fun i => (B i).card) R H)) := by
    unfold periodTowerResolve
    dsimp only [T,V,E,rows,point]
    rw [found]
    simp only [Option.map_some, Finset.card_image_of_injective _ (ZMod.val_injective p)]
  have absInt := periodRelativeBasis_integralDual hz hB
  by_cases pole : periodTowerHighTest p n q.x point = true
  · rw [ite_eq_left pole] at resolve
    refine ⟨_,resolve,?_⟩
    have arithmetic := periodTowerLineWrite_spec hz incl hA hB sA sB ids R Y.1 b sel
    have coeff : 1 ≤ q.r := by
      have h : 0 < Θ := by exact_mod_cast pol.pos
      change (1 : ℚ) ≤ ((Θ^11 : ℕ) : ℚ)
      exact_mod_cast Nat.pow_pos (n := 11) h
    have bint (j : Fin d) : IsIntegral ℤ (b j) := sel j ▸ absInt.1 (ids j)
    have bnd (j : Fin d) (w : Place L) : |w (b j)| ≤ (p : ℝ) := by
      rw [sel j]
      exact (Finset.single_le_sum (fun i _ => abs_nonneg (w (β i))) (Finset.mem_univ (ids j))).trans
        (periodRowBound hz hB w)
    have shift := periodRelativeCovolShift_le_log (L := L) hz hA sA hp
    have inC : ∀ Y' ∈ C, U.lat.degree.IsTerm Y' := by
      intro Y' mem'
      obtain ⟨y,hy,rfl⟩ := mem_chainOf.1 mem'
      exact terms y hy
    obtain ⟨xmem,xnz⟩ := periodTowerFirstVector_spec Y ypos
    have memC : Y.read ∈ C := mem_chainOf.2 ⟨Y,mem,rfl⟩
    have large := test.1 pole
    have lin := periodTowerHighLine q coeff b p hp bint bnd shift J inj U.lat eq
      C Y.read bot top inC memC ypos.ne' first gap large xmem xnz
    change q.IsLine (Submodule.span L {![β.equivFun.symm (periodTowerLineWrite T V
      (periodRelativeFrame rows ids) R Y.1),1]})
    rw [arithmetic lin.1]
    exact lin.2
  · rw [ite_eq_right pole] at resolve
    refine ⟨_,resolve,?_⟩
    have arithmetic := periodTowerFormWrite_spec hz incl hA hB sA sB ids R H inj b sel
    have small := le_of_not_gt (fun h => pole (test.2 h))
    have pOne := periodTowerFirstTerm_polygon W bot top terms Y mem ypos first
    have gramOver : (N.pull J inj).metric.Over (Jᵀ * (periodRelativeTraceGram (periodRelativePlaneBasis b) q.gram * J)) := by
      have metricOver : N.metric.Over (periodRelativeTraceGram (periodRelativePlaneBasis b) q.gram) :=
        Metric.over_ofE _ _
      change (N.metric.pullBack J inj).Over _
      simpa only [Matrix.mul_assoc] using metricOver.pullBack J inj
    have tMap (v : Place F) : U.T.map v =
        (Jᵀ * (periodRelativeTraceGram (periodRelativePlaneBasis b) q.gram * J)).map v := by
      rw [← gramOver v, ← eq]
      exact (U.over v).symm
    have reA : 0 < (a : ℝ) := Rat.cast_pos.2 apos
    have r0 : 0 < 2*(d : ℝ) := by positivity
    have bound : Real.log (a : ℝ) ≤ 2*(q.kappa+4*Real.log (2*(p : ℝ))) +
        1 + 4*theta0 (periodCalibration p n) + Const.boot.Cc * (2*(d : ℝ))^2 := by
      rw [pOne] at scale
      push_cast at scale
      linarith
    let G := Jᵀ * (periodRelativeTraceGram (periodRelativePlaneBasis b) q.gram * J)
    let A' := H.map α.equivFun.symm
    have lo (v : Place F) : (3/10*((a : ℝ)/(2*d))) • G.map v ≤ A'.map v := by
      have h := low v
      rw [map_smul_ringHom, map_smul_ringHom, tMap] at h
      have s : v (((3/10*a : ℚ) : F)) = (3/10*(a : ℝ)) := by
        rw [map_ratCast]
        push_cast
        ring
      have r : v (((2*d : ℕ) : F)) = 2*(d : ℝ) := by rw [map_natCast]; push_cast; rfl
      rw [s,r] at h
      have h' := smul_le_smul_of_nonneg_left h (inv_nonneg.2 r0.le)
      rw [smul_smul, smul_smul, inv_mul_cancel₀ r0.ne', one_smul] at h'
      have coeff : (2*(d : ℝ))⁻¹*(3/10*(a : ℝ)) = 3/10*((a : ℝ)/(2*d)) := by ring
      rw [coeff] at h'
      exact h'
    have hi (v : Place F) : A'.map v ≤ ((a : ℝ)/(2*d)) • G.map v := by
      have h := high v
      rw [map_smul_ringHom, map_smul_ringHom, tMap] at h
      have r : v (((2*d : ℕ) : F)) = 2*(d : ℝ) := by rw [map_natCast]; push_cast; rfl
      rw [r,map_ratCast] at h
      have h' := smul_le_smul_of_nonneg_left h (inv_nonneg.2 r0.le)
      rw [smul_smul, smul_smul, inv_mul_cancel₀ r0.ne', one_smul] at h'
      simpa only [div_eq_mul_inv, mul_comm] using h'
    have valid := periodTowerFormReply q (periodRelativePlaneBasis b) β hp n0 np degree dn
      (le_refl _) absInt.1 absInt.2 J A' inj reA bound (eq ▸ integral) lo hi
    change q.IsForm _ ((periodTowerFormWrite T V E (periodRelativeFrameInv rows ids)
      (fun i => (B i).card) R H).map β.equivFun.symm)
    rw [arithmetic]
    exact valid

end PrimeFiltration.OneField
