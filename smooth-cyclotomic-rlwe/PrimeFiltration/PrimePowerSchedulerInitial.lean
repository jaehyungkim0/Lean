import PrimeFiltration.PrimePowerInitialWeyl
import PrimeFiltration.PrimePowerShapeModel
import PrimeFiltration.TableShapeModel
import PrimeFiltration.PeriodSchedulerSlack

namespace PrimeFiltration

open QL QL.P01 QL.Shape QL.Approx QL.Boot Matrix Module NumberField Real Finset OneField
open scoped Classical

/-- The initial table uses the integral multiple of the encoded metric on
each reduced shape, with the exact written trace bound. -/
noncomputable def primePowerInitialTable {n δ D : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (x : WrittenLattice n δ) (ν : upTo δ D) : WrittenNormalizedMajorant n (writtenShapeRank ν.1) :=
  primePowerInitialWeylMajorant T x ν.1 (Enumeration.equiv (SST ν.1))

/-- Initialize all written shapes using the supplied coordinates of the unit. -/
noncomputable def tableInitialTable {n δ D : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (one : Fin n → ℚ) (x : WrittenLattice n δ) (ν : upTo δ D) :
    WrittenNormalizedMajorant n (writtenShapeRank ν.1) :=
  tableInitialWeylMajorant T one x ν.1 (Enumeration.equiv (SST ν.1))

variable {m n δ : ℕ} [NeZero m] {K : Type} [Field K] [NumberField K]
    {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ F} {A : Fin n → Finset (ZMod m)} {T : Fin n → Fin n → Fin n → ℚ} [IsTotallyReal F]

omit [IsTotallyReal F] in
private theorem initialChain_eq (U : LatData F (Fin δ)) (x : WrittenLattice n δ)
    (hx : IsEncodingOf θ x U.lat) :
    chainOf WrittenSaturated.read [writtenSaturatedZero θ U.lat, writtenSaturatedWhole θ x U.lat hx] =
      {⊥, ⊤} := by
  classical
  ext Y
  simp [mem_chainOf, writtenSaturatedZero_read, writtenSaturatedWhole_read, eq_comm]

set_option maxHeartbeats 1800000 in
theorem primePowerInitialTable_inv [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]
    {N : ℕ} {η : ℚ} {Θ : ℚ} (P : Setting Const.boot N δ η)
    (calibration : P.cQ = 22 * log Θ)
    (hz : IsPrimitiveRoot ζ m) (pres : IsPrimePowerPeriodPresentation ζ F θ A)
    (hT : IsMultiplicationTable θ T)
    (hOne : θ.equivFun.symm (fun i => (primePowerUnitRow T i : ℚ)) = 1)
    (U : LatData F (Fin δ)) (x : WrittenLattice n δ) (hx : IsEncodingOf θ x U.lat) (v₀ : Place F)
    {a : ℚ} (ha : Near a (max 1 (log (writtenIntegralMetricScale x) - 2 * U.lat.slopeOfLattice))) :
    let X := primePowerComputedShapeModel P calibration hz pres hT hOne U x hx v₀
    let W := [writtenSaturatedZero θ U.lat, writtenSaturatedWhole θ x U.lat hx]
    ∀ O, X.Ones O → X.Inv O (primePowerInitialTable T x) W a ∧ P.Astar < a := by
  intro X W O ones
  classical
  let R := primePowerShapeKit m T x (WrittenSaturated θ U.lat) WrittenSaturated.rank
    (fun W => writtenDegreeCorners T x.2 (W.map Subtype.val)) (periodPolygonBound n N δ P.M Θ)
  let C : R.Tab P.D := primePowerInitialTable T x
  let b := writtenIntegralMetricScale x
  have pair : chainOf X.sat W = {⊥, ⊤} := initialChain_eq U x hx
  have atRank (g : ℕ) (hg : g ≤ δ) : X.p W g = g * U.lat.slopeOfLattice := by
    unfold Model.p
    rw [pair, ← U.lat.degree_mu]
    exact U.lat.degree.polygonOf_pair (hg.trans U.lat.rk_fin.ge)
  have ha₁ : (1 : ℝ) ≤ a := (le_max_left ..).trans ha.le
  have ha₀ : (0 : ℝ) ≤ a := zero_le_one.trans ha₁
  have above : P.Astar < a := P.Astar_lt_one.trans_le ha₁
  obtain ⟨B, hB⟩ := pres.2.1
  have bpos : 0 < b := (writtenIntegralMetricScale_spec_of_basis B hB x U hx v₀).1
  have read (ν : Shape δ) (hne : ν ≠ 0) (hcols : ν.cols ≤ P.D) :
      C.get ν = primePowerInitialWeylMajorant T x ν (Enumeration.equiv (SST ν)) := by
    simp [C, Kit.Tab.get, hne, hcols, primePowerInitialTable]
  have family : X.Family C := by
    intro ν _ hne hcols
    rw [read ν hne hcols]
    exact primePowerInitialWeylMajorant_spec hT hOne B hB x U hx v₀ ν (Enumeration.equiv (SST ν))
  have slack : P.Slack (X.p W) (X.H O C) a := by
    refine ⟨ha₀, ?_⟩
    intro ν reduced hne hcols
    have rc : 0 < dimV ν := dimV_pos _
    have same : writtenShapeRank ν = dimV ν := by
      simp [writtenShapeRank, Enumeration.card_eq, dimV_eq_card]
    have mulSize : ν.size = ∑ g ∈ Icc 1 δ, ν.mult g * g := by
      calc
        ν.size = (∑ g ∈ Icc 1 δ, ν.mult g • ω δ g).size := congrArg Shape.size ν.sum_mult_smul_ω.symm
        _ = _ := by
          simp only [size_sum, size_smul]
          exact Finset.sum_congr rfl fun _ hg => by rw [size_ω (mem_Icc.1 hg).2]
    have sizeLog : (ν.size : ℝ) * log b ≤ 2 * ν.eval (X.p W) + (a : ℝ) * ν.f := by
      rw [mulSize, ν.eval_eq, ν.f_eq]
      push_cast only [Nat.cast_sum, Nat.cast_mul]
      rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun g hg => ?_
      have gg := mem_Icc.1 hg
      by_cases e : g = δ
      · subst g
        simp [show ν.mult δ = 0 from reduced]
      · have lt : g < δ := lt_of_le_of_ne gg.2 e
        have bound := Setting.pow_le_exp (by exact_mod_cast bpos) ((le_max_right ..).trans ha.le)
          ha₀ (atRank g gg.2) lt
        rw [← log_le_iff_le_exp (by positivity), log_pow] at bound
        calc _ = (ν.mult g : ℝ) * ((g : ℝ) * log b) := by ring
          _ ≤ (ν.mult g : ℝ) * (2 * X.p W g + (a : ℝ) * tg δ g) :=
            mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg _)
          _ = _ := by ring
    rw [X.H_of_isReduced reduced, read ν hne hcols]
    change log (((writtenShapeRank ν : ℚ) * (b : ℚ)^ν.size : ℚ) : ℝ) ≤ _
    push_cast
    rw [same, log_mul (by positivity) (by positivity), log_pow]
    have bound := P.log_rk_le Const.boot_good (Nat.one_le_iff_ne_zero.2 fun e => hne (cols_eq_zero.1 e))
      rc (dimV_le ν)
    linarith [log_nonneg (by norm_num : (1 : ℝ) ≤ 4)]
  have r₀ : X.sat (writtenSaturatedZero θ U.lat) = ⊥ := writtenSaturatedZero_read θ U.lat
  have r₁ : X.sat (writtenSaturatedWhole θ x U.lat hx) = ⊤ := writtenSaturatedWhole_read θ x U.lat hx
  refine ⟨⟨⟨ones,family,by simp [pair],by simp [pair],above.le,slack⟩,?_,?_⟩,above⟩
  · intro V hV
    rcases List.mem_pair.1 hV with rfl | rfl
    · rw [r₀]; exact U.lat.degree.isTerm_bot
    · rw [r₁]; exact U.lat.degree.isTerm_top
  · apply List.pairwise_pair.2
    have first := X.rank_eq (writtenSaturatedZero θ U.lat)
    have last := X.rank_eq (writtenSaturatedWhole θ x U.lat hx)
    rw [first, last, r₀, r₁, U.lat.degree.rk_bot, X.rk_top]
    exact two_pos.trans_le P.two_le_δ

set_option maxHeartbeats 1800000 in
omit [NeZero m] in
theorem tableInitialTable_inv [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]
    {N : ℕ} {η : ℚ} {Θ : ℚ} (P : Setting Const.boot N δ η)
    (calibration : P.cQ = 22 * log Θ)
    (room : ∀ v : Place F, ∑ j, |v (θ j)| ≤ (m : ℝ))
    (B : Basis (Fin n) ℤ (𝓞 F)) (hB : ∀ i, (B i : F) = θ i)
    (hT : IsMultiplicationTable θ T) (one : Fin n → ℚ) (hOne : θ.equivFun.symm one = 1)
    (U : LatData F (Fin δ)) (x : WrittenLattice n δ) (hx : IsEncodingOf θ x U.lat) (v₀ : Place F)
    {a : ℚ} (ha : Near a (max 1 (log (writtenIntegralMetricScale x) - 2 * U.lat.slopeOfLattice))) :
    let X := tableComputedShapeModel P calibration room B hB hT one hOne U x hx v₀
    let W := [writtenSaturatedZero θ U.lat, writtenSaturatedWhole θ x U.lat hx]
    ∀ O, X.Ones O → X.Inv O (tableInitialTable T one x) W a ∧ P.Astar < a := by
  intro X W O ones
  classical
  let R := tableShapeKit m T one x (WrittenSaturated θ U.lat) WrittenSaturated.rank
    (fun W => writtenDegreeCorners T x.2 (W.map Subtype.val)) (periodPolygonBound n N δ P.M Θ)
  let C : R.Tab P.D := tableInitialTable T one x
  let b := writtenIntegralMetricScale x
  have pair : chainOf X.sat W = {⊥, ⊤} := initialChain_eq U x hx
  have atRank (g : ℕ) (hg : g ≤ δ) : X.p W g = g * U.lat.slopeOfLattice := by
    unfold Model.p
    rw [pair, ← U.lat.degree_mu]
    exact U.lat.degree.polygonOf_pair (hg.trans U.lat.rk_fin.ge)
  have ha₁ : (1 : ℝ) ≤ a := (le_max_left ..).trans ha.le
  have ha₀ : (0 : ℝ) ≤ a := zero_le_one.trans ha₁
  have above : P.Astar < a := P.Astar_lt_one.trans_le ha₁
  have bpos : 0 < b := (writtenIntegralMetricScale_spec_of_basis B hB x U hx v₀).1
  have read (ν : Shape δ) (hne : ν ≠ 0) (hcols : ν.cols ≤ P.D) :
      C.get ν = tableInitialWeylMajorant T one x ν (Enumeration.equiv (SST ν)) := by
    simp [C, Kit.Tab.get, hne, hcols, tableInitialTable]
  have family : X.Family C := by
    intro ν _ hne hcols
    rw [read ν hne hcols]
    exact tableInitialWeylMajorant_spec hT one hOne B hB x U hx v₀ ν (Enumeration.equiv (SST ν))
  have slack : P.Slack (X.p W) (X.H O C) a := by
    refine ⟨ha₀, ?_⟩
    intro ν reduced hne hcols
    have rc : 0 < dimV ν := dimV_pos _
    have same : writtenShapeRank ν = dimV ν := by
      simp [writtenShapeRank, Enumeration.card_eq, dimV_eq_card]
    have mulSize : ν.size = ∑ g ∈ Icc 1 δ, ν.mult g * g := by
      calc
        ν.size = (∑ g ∈ Icc 1 δ, ν.mult g • ω δ g).size := congrArg Shape.size ν.sum_mult_smul_ω.symm
        _ = _ := by
          simp only [size_sum, size_smul]
          exact Finset.sum_congr rfl fun _ hg => by rw [size_ω (mem_Icc.1 hg).2]
    have sizeLog : (ν.size : ℝ) * log b ≤ 2 * ν.eval (X.p W) + (a : ℝ) * ν.f := by
      rw [mulSize, ν.eval_eq, ν.f_eq]
      push_cast only [Nat.cast_sum, Nat.cast_mul]
      rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun g hg => ?_
      have gg := mem_Icc.1 hg
      by_cases e : g = δ
      · subst g
        simp [show ν.mult δ = 0 from reduced]
      · have lt : g < δ := lt_of_le_of_ne gg.2 e
        have bound := Setting.pow_le_exp (by exact_mod_cast bpos) ((le_max_right ..).trans ha.le)
          ha₀ (atRank g gg.2) lt
        rw [← log_le_iff_le_exp (by positivity), log_pow] at bound
        calc _ = (ν.mult g : ℝ) * ((g : ℝ) * log b) := by ring
          _ ≤ (ν.mult g : ℝ) * (2 * X.p W g + (a : ℝ) * tg δ g) :=
            mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg _)
          _ = _ := by ring
    rw [X.H_of_isReduced reduced, read ν hne hcols]
    change log (((writtenShapeRank ν : ℚ) * (b : ℚ)^ν.size : ℚ) : ℝ) ≤ _
    push_cast
    rw [same, log_mul (by positivity) (by positivity), log_pow]
    have bound := P.log_rk_le Const.boot_good (Nat.one_le_iff_ne_zero.2 fun e => hne (cols_eq_zero.1 e))
      rc (dimV_le ν)
    linarith [log_nonneg (by norm_num : (1 : ℝ) ≤ 4)]
  have r₀ : X.sat (writtenSaturatedZero θ U.lat) = ⊥ := writtenSaturatedZero_read θ U.lat
  have r₁ : X.sat (writtenSaturatedWhole θ x U.lat hx) = ⊤ := writtenSaturatedWhole_read θ x U.lat hx
  refine ⟨⟨⟨ones,family,by simp [pair],by simp [pair],above.le,slack⟩,?_,?_⟩,above⟩
  · intro V hV
    rcases List.mem_pair.1 hV with rfl | rfl
    · rw [r₀]; exact U.lat.degree.isTerm_bot
    · rw [r₁]; exact U.lat.degree.isTerm_top
  · apply List.pairwise_pair.2
    have first := X.rank_eq (writtenSaturatedZero θ U.lat)
    have last := X.rank_eq (writtenSaturatedWhole θ x U.lat hx)
    rw [first, last, r₀, r₁, U.lat.degree.rk_bot, X.rk_top]
    exact two_pos.trans_le P.two_le_δ

omit [NeZero m] in
theorem primePowerInitialSlack_near [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]
    (hT : IsMultiplicationTable θ T)
    (B : Basis (Fin n) ℤ (𝓞 F)) (hB : ∀ i, (B i : F) = θ i)
    (U : LatData F (Fin δ)) (x : WrittenLattice n δ) (hx : IsEncodingOf θ x U.lat) :
    Near (periodInitialSlack T x) (max 1 (log (writtenIntegralMetricScale x) - 2 * U.lat.slopeOfLattice)) := by
  let w := (writtenDegreePoint T x.2 (writtenLatticeCarrier x)).2
  have hs := (writtenDegreePoint_spec_of_table hT (writtenPeriodDiscriminant_eq_of_table hT B hB) x U.lat hx (writtenSaturatedWhole θ x U.lat hx)).2
  change (w : ℝ) = _ at hs
  rw [writtenSaturatedWhole_read] at hs
  change (w : ℝ) = exp (-(2*n*U.lat.deg)) at hs
  have hn : 0 < n := by rw [← Fintype.card_fin n, ← finrank_eq_card_basis θ]; exact finrank_pos
  have slope : slopeOf n δ w = U.lat.slopeOfLattice := by
    unfold slopeOf
    rw [hs, log_exp, neg_neg]
    change _ = U.lat.metric.degree U.lat.carrierModule / U.lat.rank
    rw [U.lat.rk_fin]
    push_cast
    change 2 * (n : ℝ) * U.lat.deg / (2 * (n : ℝ) * δ) = U.lat.deg / (δ : ℝ)
    rw [mul_div_mul_left _ _ (by positivity : (2 * (n : ℝ)) ≠ 0)]
  let a := max 1 (log (writtenIntegralMetricScale x) - 2 * slopeOf n δ w)
  have near : Near (periodInitialSlack T x) a :=
    simeq_spec (one_pos.trans_le (le_max_left ..))
  have eq : a = max 1 (log (writtenIntegralMetricScale x) - 2 * U.lat.slopeOfLattice) := by
    dsimp only [a]
    rw [slope]
  exact eq ▸ near

end PrimeFiltration
