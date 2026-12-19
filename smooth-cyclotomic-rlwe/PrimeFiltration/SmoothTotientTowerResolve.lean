import PrimeFiltration.PrimePowerTowerThreshold
import PrimeFiltration.SmoothTotientTowerLine
import PrimeFiltration.PrimePowerRounding

namespace PrimeFiltration

open QL QL.P01 QL.Approx QL.RankTwo Matrix Module NumberField OneField
open scoped MatrixOrder

variable {M cap n m d : ℕ} [NeZero M] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {M} ℚ K] {ζ : K}
    {F L : IntermediateField ℚ K} [IsTotallyReal F] [IsTotallyReal L]
    {α : Basis (Fin n) ℚ F} {β : Basis (Fin m) ℚ L}
    {T : Fin m → Fin m → Fin m → ℚ} {V : Fin n → Fin n → Fin n → ℚ}
    {E : Matrix (Fin m) (Fin n) ℚ}

omit [IsTotallyReal L] in
/-- The ordinary trace-dual vectors of every integral basis are cleared by the conductor. -/
theorem cyclotomic_traceDual_integral (hz : IsPrimitiveRoot ζ M) (B : Basis (Fin m) ℤ (𝓞 L))
    (basis : ∀ j, (B j : L) = β j) (i : Fin m) : IsIntegral ℤ ((M : L) * β.traceDual i) := by
  apply cyclotomic_clearIntermediateTraceDual hz L
  intro y hy
  let v : 𝓞 L := ⟨y, hy⟩
  have expansion : y = ∑ j, B.repr v j • β j := by
    have h := congrArg (algebraMap (𝓞 L) L) (B.sum_repr v)
    change algebraMap (𝓞 L) L v = _
    simpa only [map_sum, map_zsmul, basis] using h.symm
  rw [expansion, Finset.mul_sum, map_sum]
  apply IsIntegral.sum
  intro j _
  rw [mul_smul_comm, map_zsmul, Basis.trace_traceDual_mul]
  split <;> simp only [zsmul_eq_mul, mul_one, mul_zero]
  · exact isIntegral_intCast _
  · exact isIntegral_zero

/-- Use the certified first term and terminal metric to write a line
or a lifted integral form over the parent field. -/
noncomputable def smoothTowerResolve (M : ℕ)
    (T : Fin m → Fin m → Fin m → ℚ) (V : Fin n → Fin n → Fin n → ℚ)
    (E : Matrix (Fin m) (Fin n) ℚ)
    (x : ℚ) (ids : Fin d → Fin m) (lattice : WrittenLattice n (2*d))
    (R H : Matrix (Fin (2*d)) (Fin (2*d)) (Fin n → ℚ))
    {U : HermitianLattice F (Fin (2*d))} (W : List (WrittenSaturated α U)) :
    Option (WrittenPlaneReply m) :=
  let rows := periodRelativeBlocks T E
  (periodTowerFirstTerm W).map fun Y =>
    if periodTowerHighTest M n x (writtenDegreePoint V lattice.2 Y.1) then
      .inr (towerLineWrite T V (periodRelativeFrame rows ids) R Y.1)
    else
      .inl (towerFormWrite M T V E (periodRelativeFrameInv rows ids) R H)

set_option maxHeartbeats 4400000 in
/-- The actual written reply is correct from the ending child certificate,
the terminal integral form and its scale bound. -/
theorem smoothTowerResolve_spec (hz : IsPrimitiveRoot ζ M) (largeM : 2 < M) (incl : F ≤ L)
    (BA : Basis (Fin n) ℤ (𝓞 F)) (bA : ∀ i, (BA i : F) = α i)
    (BB : Basis (Fin m) ℤ (𝓞 L)) (bB : ∀ i, (BB i : L) = β i)
    (bounded : ∀ j (w : Place L), |w (β j)| ≤ (M : ℝ))
    (hT : IsMultiplicationTable β T) (hV : IsMultiplicationTable α V)
    (hE : ∀ i j, E i j = β.repr (IntermediateField.inclusion incl (α j)) i)
    (Θ : ℕ) (pol : IsPow2 (Θ : ℚ)) (t : Fin m → ℚ)
    (ids : Fin d → Fin m) (lattice : WrittenLattice n (2*d))
    (dn : d ≤ cap)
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
    ∀ s : ℚ, 0 < s →
    U.lat.IsIntegralForm (H.map α.equivFun.symm) →
    TotLe (((3/10*s : ℚ) : F) • U.T) (((2*d : ℕ) : F) • H.map α.equivFun.symm) →
    TotLe (((2*d : ℕ) : F) • H.map α.equivFun.symm) ((s : F) • U.T) →
    Real.log (s : ℝ) ≤ 2 * U.lat.polygonOf C 1 + 1 +
      4*theta0 (primePowerCalibration cap M n) + Const.boot.Cc * ((2*d : ℕ) : ℝ)^2 →
    ∃ answer, smoothTowerResolve M T V E
      q.x ids lattice R H W = some answer ∧
      WrittenPlaneReply.Correct β Θ pol (primePowerTowerQuality M cap : ℚ) t answer := by
  intro q b sel N eq ordered C bot top terms gap s apos integral low high scale
  let : Algebra F L := (IntermediateField.inclusion incl).toRingHom.toAlgebra
  let : IsScalarTower ℚ F L := IsScalarTower.of_algHom (IntermediateField.inclusion incl)
  let J := R.map α.equivFun.symm
  have degree : finrank F L = d := by rw [finrank_eq_card_basis b,Fintype.card_fin]
  have nd : finrank ℚ F = n := by rw [finrank_eq_card_basis α,Fintype.card_fin]
  have n0 : 0 < n := nd ▸ finrank_pos
  have d0 : 0 < d := degree ▸ finrank_pos
  have m0 := NeZero.pos M
  have total : finrank ℚ K ≤ M :=
    (IsCyclotomicExtension.Rat.finrank M K).le.trans (Nat.totient_le _)
  have rankBound (S : IntermediateField ℚ K) : finrank ℚ S ≤ M := by
    apply Nat.le_trans _ total
    rw [← finrank_mul_finrank ℚ S K]
    exact Nat.le_mul_of_pos_right _ finrank_pos
  have np : n ≤ M := nd ▸ rankBound F
  have md : finrank ℚ L = m := (finrank_eq_card_basis β).trans (Fintype.card_fin _)
  have mp : m ≤ M := md ▸ rankBound L
  have clear_pos : 0 < M*m := Nat.mul_pos m0 (md ▸ finrank_pos)
  have clear_cap : M*m ≤ M^2 := by rw [pow_two]; exact Nat.mul_le_mul_left M mp
  have nonzero : (⊥ : U.lat.Saturated) < ⊤ := by
    apply bot_lt_iff_ne_bot.2
    intro e
    have z := congrArg U.lat.degree.rk e
    rw [U.lat.degree_rk_top, U.lat.degree.rk_bot, U.lat.rk_eq_card, Fintype.card_fin] at z
    omega
  obtain ⟨Y,found,mem,ypos,first⟩ := periodTowerFirstTerm_spec W ordered top nonzero terms
  let rows := periodRelativeBlocks T E
  let point := writtenDegreePoint V lattice.2 Y.1
  have test := primePowerTowerHighTest_spec m0 hV BA bA U.lat lattice enc Y ypos (one_pos.trans_le q.one_le_x)
  change periodTowerHighTest M n q.x point = true ↔
    q.kappa + 4 * Real.log (2 * (M : ℝ)) < U.lat.degree.slope ⊥ Y.read at test
  have resolve : smoothTowerResolve M T V E
      q.x ids lattice R H W =
    some (if periodTowerHighTest M n q.x point then
        .inr (towerLineWrite T V (periodRelativeFrame rows ids) R Y.1)
      else .inl (towerFormWrite M T V E (periodRelativeFrameInv rows ids) R H)) := by
    unfold smoothTowerResolve
    rw [found]
    rfl
  have absInt (i : Fin m) : IsIntegral ℤ (β i) := bB i ▸ (BB i).2
  have dualInt (i : Fin m) : IsIntegral ℤ (((M*m : ℕ) : L) * β.traceDual i) := by
    rw [Nat.cast_mul, mul_comm (M : L), mul_assoc]
    exact (isIntegral_natCast m).mul (cyclotomic_traceDual_integral hz BB bB i)
  by_cases pole : periodTowerHighTest M n q.x point = true
  · rw [ite_eq_left pole] at resolve
    refine ⟨_,resolve,?_⟩
    have arithmetic := towerLineWrite_spec incl hT hV hE ids R Y.1 b sel
    have coeff : 1 ≤ q.r := by
      have h : 0 < Θ := by exact_mod_cast pol.pos
      change (1 : ℚ) ≤ ((Θ^11 : ℕ) : ℚ)
      exact_mod_cast Nat.pow_pos (n := 11) h
    have bint (j : Fin d) : IsIntegral ℤ (b j) := sel j ▸ absInt (ids j)
    have bnd (j : Fin d) (w : Place L) : |w (b j)| ≤ (M : ℝ) := by
      rw [sel j]
      exact bounded _ _
    have shift : periodRelativeCovolShift F L ≤ Real.log (M : ℝ) := by
      unfold periodRelativeCovolShift
      have upper := (abs_le.mp (cyclotomic_subfield_log_covol (m := M) F)).2
      have lower := (abs_le.mp (cyclotomic_subfield_log_covol (m := M) L)).1
      linarith
    have inC : ∀ Y' ∈ C, U.lat.degree.IsTerm Y' := by
      intro Y' mem'
      obtain ⟨y,hy,rfl⟩ := mem_chainOf.1 mem'
      exact terms y hy
    obtain ⟨xmem,xnz⟩ := periodTowerFirstVector_spec Y ypos
    have memC : Y.read ∈ C := mem_chainOf.2 ⟨Y,mem,rfl⟩
    have large := test.1 pole
    have lin := periodTowerHighLine q coeff b M largeM bint bnd shift J inj U.lat eq
      C Y.read bot top inC memC ypos.ne' first gap large xmem xnz
    change q.IsLine (Submodule.span L {![β.equivFun.symm (towerLineWrite T V
      (periodRelativeFrame rows ids) R Y.1),1]})
    rw [arithmetic lin.1]
    exact lin.2
  · rw [ite_eq_right pole] at resolve
    refine ⟨_,resolve,?_⟩
    have arithmetic := towerFormWrite_spec incl hT hV hE M ids R H inj b sel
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
    have reA : 0 < (s : ℝ) := Rat.cast_pos.2 apos
    have r0 : 0 < 2*(d : ℝ) := by positivity
    have bound : Real.log (s : ℝ) ≤ 2*(q.kappa+4*Real.log (2*(M : ℝ))) +
        1 + 4*theta0 (primePowerCalibration cap M n) + Const.boot.Cc * (2*(d : ℝ))^2 := by
      rw [pOne] at scale
      push_cast at scale
      linarith
    let G := Jᵀ * (periodRelativeTraceGram (periodRelativePlaneBasis b) q.gram * J)
    let A' := H.map α.equivFun.symm
    have lo (v : Place F) : (3/10*((s : ℝ)/(2*d))) • G.map v ≤ A'.map v := by
      have h := low v
      rw [map_smul_ringHom, map_smul_ringHom, tMap] at h
      have sc : v (((3/10*s : ℚ) : F)) = (3/10*(s : ℝ)) := by
        rw [map_ratCast]
        push_cast
        ring
      have r : v (((2*d : ℕ) : F)) = 2*(d : ℝ) := by rw [map_natCast]; push_cast; rfl
      rw [sc,r] at h
      have h' := smul_le_smul_of_nonneg_left h (inv_nonneg.2 r0.le)
      rw [smul_smul, smul_smul, inv_mul_cancel₀ r0.ne', one_smul] at h'
      have coeff : (2*(d : ℝ))⁻¹*(3/10*(s : ℝ)) = 3/10*((s : ℝ)/(2*d)) := by ring
      rw [coeff] at h'
      exact h'
    have hi (v : Place F) : A'.map v ≤ ((s : ℝ)/(2*d)) • G.map v := by
      have h := high v
      rw [map_smul_ringHom, map_smul_ringHom, tMap] at h
      have r : v (((2*d : ℕ) : F)) = 2*(d : ℝ) := by rw [map_natCast]; push_cast; rfl
      rw [r,map_ratCast] at h
      have h' := smul_le_smul_of_nonneg_left h (inv_nonneg.2 r0.le)
      rw [smul_smul, smul_smul, inv_mul_cancel₀ r0.ne', one_smul] at h'
      simpa only [div_eq_mul_inv, mul_comm] using h'
    have valid := primePowerTowerFormReply q (periodRelativePlaneBasis b) β m0 n0 np degree dn
      clear_pos clear_cap absInt dualInt J A' inj reA bound (eq ▸ integral) lo hi
    change q.IsForm _ ((towerFormWrite M T V E (periodRelativeFrameInv rows ids)
      R H).map β.equivFun.symm)
    rw [arithmetic]
    exact valid

/-- Both written branches can be evaluated in polynomial work on the
child certificate and the supplied field tables. -/
theorem smoothTowerResolve_poly {Γ : Ctx} {M n m d : Γ.ι → ℕ}
    {K : Γ.ι → Type} [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    {F : ∀ i, IntermediateField ℚ (K i)}
    {α : ∀ i, Basis (Fin (n i)) ℚ (F i)} {U : ∀ i, HermitianLattice (F i) (Fin (2*d i))}
    {T : ∀ i, Fin (m i) → Fin (m i) → Fin (m i) → ℚ}
    {V : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ} {E : ∀ i, Matrix (Fin (m i)) (Fin (n i)) ℚ}
    {x : Γ.ι → ℚ} {ids : ∀ i, Fin (d i) → Fin (m i)}
    {lattice : ∀ i, WrittenLattice (n i) (2*d i)}
    {R H : ∀ i, Matrix (Fin (2*d i)) (Fin (2*d i)) (Fin (n i) → ℚ)}
    {W : ∀ i, List (WrittenSaturated (α i) (U i))}
    (hM : Poly Γ M) (hn : PolyU Γ n) (hm : PolyU Γ m) (hd : PolyU Γ d)
    (hT : Poly Γ T) (hV : Poly Γ V) (hE : Poly Γ E) (hx : Poly Γ x) (hi : Poly Γ ids)
    (hLat : Poly Γ lattice) (hR : Poly Γ R) (hH : Poly Γ H) (hW : Poly Γ W) :
    Poly Γ fun i => smoothTowerResolve (α := α i) (U := U i)
      (M i) (T i) (V i) (E i) (x i) (ids i) (lattice i) (R i) (H i) (W i) := by
  have rows := periodRelativeBlocks_poly hn hm hT hE
  have read := periodRelativeFrame_poly hn hm hd rows hi
  have write := periodRelativeFrameInv_poly hn hm hd rows hi
  let r := (Poly.un_const 2).un_mul hd
  unfold smoothTowerResolve
  apply Poly.option_map (periodTowerFirstTerm_poly hn.toPoly hW)
  let Δ := Γ.ext (fun i => WrittenSaturated (α i) (U i)) (fun i y => periodTowerFirstTerm (W i) = some y)
  have group : Poly Δ (fun i => i.2.1.1) := Poly.var.val
  have point := writtenDegreePoint_poly hn.weaken r.weaken hV.weaken hLat.snd.weaken group
  have rank : PolyU Δ (fun i => (writtenDegreePoint (V i.1) (lattice i.1).2 i.2.1.1).1) :=
    PolyU.of_bd point.fst (group.un_zrank.bd.of_le fun _ => Nat.div_le_self ..)
  let line (i : Δ.ι) : WrittenPlaneReply (m i.1) :=
    .inr (towerLineWrite (T i.1) (V i.1)
      (periodRelativeFrame (periodRelativeBlocks (T i.1) (E i.1)) (ids i.1)) (R i.1) i.2.1.1)
  have hline : Poly Δ line :=
    (towerLineWrite_poly hn.weaken hm.weaken hd.weaken hT.weaken hV.weaken
      read.weaken hR.weaken group).inr
  let form (i : Γ.ι) : WrittenPlaneReply (m i) :=
    .inl (towerFormWrite (M i) (T i) (V i) (E i)
      (periodRelativeFrameInv (periodRelativeBlocks (T i) (E i)) (ids i)) (R i) (H i))
  have hform : Poly Γ form :=
    (towerFormWrite_poly hM hn hm hd hT hV hE write hR hH).inl
  exact Poly.ite' ((periodTowerHighTest_poly hM.weaken hn.weaken hx.weaken point rank).eq (Poly.const true))
    hline hform.weaken

end PrimeFiltration
