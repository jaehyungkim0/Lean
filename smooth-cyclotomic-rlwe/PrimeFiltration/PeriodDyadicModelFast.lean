import PrimeFiltration.PeriodWeylFine
import PrimeFiltration.PeriodPolygonRankBounds
import PrimeFiltration.PeriodSchedulerSettingCost
import QL.P01.Counts.Sizes.Approx

namespace PrimeFiltration.OneField

open QL QL.P01 QL.Approx QL.Shape QL.Boot Matrix Module NumberField Real

-- The left counter in Proposition D.4 depends on the rank and slack.
private theorem periodSchedulerLeft_bounded {Γ : Ctx} {N δ : Γ.ι → ℕ} {η A₀ : Γ.ι → ℚ}
    {P : ∀ i, Setting Const.boot (N i) (δ i) (η i)} (hη : Poly Γ η) (hA : Poly Γ A₀)
    (hδ : PBd Γ δ) : PBd Γ fun i => (P i).left (A₀ i) := by
  have hτ : PBd Γ fun i => 4 * tau (δ i) := (hδ.pow 2).of_le fun _ => four_mul_tau_le
  have hl := PLog.of_bd hτ
  refine (((PBdR.natCast hτ).mul ((PLog.ratCast hA).div ((PLog.ratCast hη).div hl))).ceil.add
    (.const 1)).of_le fun i => ?_
  unfold Setting.left Setting.Astar
  split_ifs
  · push_cast; exact Nat.floor_le_ceil _
  · omega

set_option maxHeartbeats 3500000 in
/-- All internal computations of the dyadic scheduler satisfy the stock
cost model when the enumeration room and starting slack are bounded. -/
theorem periodDyadicModel_exists_fast
    {Γ : Ctx} {p n δ : Γ.ι → ℕ} {η A₀ : Γ.ι → ℚ} [∀ i, Fact (p i).Prime]
    {K : Γ.ι → Type} [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    [∀ i, IsCyclotomicExtension {p i} ℚ (K i)]
    {ζ : ∀ i, K i} {F : ∀ i, IntermediateField ℚ (K i)} [∀ i, IsTotallyReal (F i)]
    {θ : ∀ i, Basis (Fin (n i)) ℚ (F i)} {A : ∀ i, Fin (n i) → Finset (ZMod (p i))}
    {U : ∀ i, LatData (F i) (Fin (δ i))}
    {x : ∀ i, WrittenLattice (n i) (δ i)}
    (hn : PolyU Γ n) (hδ : PolyU Γ δ) (hp : PolyU Γ p) (hx : Poly Γ x)
    (hη : Poly Γ η) (hA₀ : Poly Γ A₀) (hA' : PBdR Γ fun i => A₀ i)
    (hCells : Poly Γ fun i => writeCells (A i))
    (hz : ∀ i, IsPrimitiveRoot (ζ i) (p i)) (pres : ∀ i, IsPeriodPresentation (ζ i) (F i) (θ i) (A i))
    (size : ∀ i a, (A i a).card = finrank (F i) (K i))
    (realField : ∀ i (w : F i →+* ℂ), ∃ v : F i →+* ℝ, w = Complex.ofRealHom.comp v)
    (enc : ∀ i, IsEncodingOf (θ i) (x i) (U i).lat) (v₀ : ∀ i, Place (F i))
    (ok : ∀ i, ParOk (periodCalibration (p i) (n i), δ i, η i))
    (space : Roomy Γ δ fun i => (periodSchedulerSetting (ok i)).D) :
    let P i := periodSchedulerSetting (ok i)
    let T i := periodMultiplicationTable (p i) (fun a => (A i a).image ZMod.val)
    let X i := periodDyadicShapeModel (P i) (periodSchedulerSetting_cQ (ok i)) (hz i)
      (pres i) (size i) (realField i) (U i) (x i) (enc i) (v₀ i)
    ∃ y : Γ.ι → ℕ, PBd Γ y ∧
      Model.Fast Γ X (fun i => PeriodSchedulerTrim (p i) (T i) (x i)) A₀ (fun i => y i) := by
  intro P T X
  let N i := periodCalibration (p i) (n i)
  let Θ i := periodSchedulerTheta (p i) (n i) (δ i) (η i)
  let corner (i : Γ.ι) (W : List (WrittenSaturated (θ i) (U i).lat)) :=
    writtenDegreeCorners (T i) (x i).2 (W.map Subtype.val)
  let R i := periodDyadicShapeKit (p i) (T i) (x i) (WrittenSaturated (θ i) (U i).lat)
    WrittenSaturated.rank (corner i) (periodPolygonBound (n i) (N i) (δ i) (P i).M (Θ i))
  have hT : Poly Γ T := (periodMultiplicationTable_poly hp.toPoly (readPeriodCells_poly hn hCells)).congr
    fun i => congrArg (periodMultiplicationTable (p i)) (readPeriodCells_write (A i))
  obtain ⟨hM,hD,_,hΘ⟩ := periodSchedulerSetting_poly hp hn hδ hη ok space
  have hN : PBd Γ N := hD.bd.of_le fun i => periodCalibration_le_schedulerD (ok i)
  have hR : Kit.Fast Γ R :=
    periodDyadicShapeKit_fast hp.toPoly hn hδ hT hx (space.of_le fun i => by
      unfold room
      gcongr
      omega) (fun o _ hY => writtenSaturated_rank_poly (hn.toPoly.le o) hY)
  obtain ⟨ϖ,hϖ,degree⟩ := writtenPeriodDegree_upper hn hδ hx hT hz pres size enc
  obtain ⟨slack,hs,hsLe⟩ := hA'
  have hθ₀ : PBdR Γ fun i => theta0 (N i) := PBdR.theta0 hN (fun i => (P i).one_le_N)
  have hC : PBdR Γ fun i => (P i).c (P i).D := PBdR.cErr hN (fun i => (P i).one_le_N) hδ.bd hD.bd
  have hZ : PBdR Γ fun i => (P i).z (P i).D := PBdR.zErr hδ.bd hD.bd
  have ceiling : PBdR Γ fun i => (X i).ceiling (A₀ i) (ϖ i) := by
    poly [Model.ceiling, cphi, hθ₀, hC, hZ, hϖ, show PBdR Γ (fun i => (A₀ i : ℝ)) from ⟨slack,hs,hsLe⟩]
  let y i := ⌈(X i).ceiling (A₀ i) (ϖ i)⌉₊
  have hy : PBd Γ y := ceiling.ceil
  have fine := writtenWeylFine_small hn.weaken hδ.weaken hp.weaken hx.weaken hy.weaken
    (space.index hδ hD) hCells.weaken (fun j => hz j.1) (fun j => pres j.1)
    (fun j => size j.1) (fun j => realField j.1) (fun j => enc j.1) (fun j => v₀ j.1)
    (fun j => two_pos.trans_le (ok j.1).two_le)
  have term := writtenPeriodTerm_small hn hδ hx hT hz pres size enc
  refine ⟨y,hy, {
    kit := hR
    M := hM
    D := hD
    room := space
    eta := hη
    left := periodSchedulerLeft_bounded (P := P) hη hA₀ hδ.bd
    tame := ?_
    fine := ?_
    term := term
    polygon := ?_
    sum := ?_ }⟩
  · intro i
    refine ⟨?_, fun _ => by change Real.log ((0 : ℚ) : ℝ) ≤ 0; simp,
      ϖ i, Nat.cast_nonneg _, ?_, Nat.le_ceil _⟩
    · intro ν c hc
      change PeriodSchedulerTrim (p i) (T i) (x i) ν ((R i).normal c)
      rw [periodDyadicShapeKit_normal]
      exact writtenWeylDyadicNormalize_tidy (p i) (T i) (x i) ν c hc.s_pos
    · intro g hg
      exact (U i).lat.degree.polygon_le (u := fun _ => ϖ i) (fun _ _ => (two_mul _).ge) (degree i)
        (hg.trans (X i).rk_top.ge)
  · refine fine.mono fun j c hc => ⟨hc.maj, ?_, hc.le⟩
    have eq := readPeriodCells_write (A j.1)
    dsimp only at eq ⊢
    simpa only [eq] using hc.tidy
  · intro Δ π₀ o S hS ans W hW
    exact Feas.step _ (writtenDegreeCorners_poly (hn.le o) (hδ.le o) (hT.le o) (hx.le o).snd
      (hW.list_map Poly.var.val))
  · intro Δ π₀ o W B g m hP hB hg hm good
    have gBd := (hδ.bd.le o).of_le fun j => (good j).2.2.2.2.1.le
    have height := periodPolygonHeight_bounded_of_rank (n := fun j => n (π₀ j)) hP hg gBd (hδ.bd.le o) fun j a mem => by
      have eq : (R (π₀ j)).polygon (W j) = corner (π₀ j) (W j) :=
        (Alg.Plain.step (S := noInterface)).value_eq _
      have m : a ∈ corner (π₀ j) (W j) := eq ▸ mem
      exact writtenDegreeCorners_rank_le (T (π₀ j)) (x (π₀ j)) (W j) a m
    have slack' : PBdR Δ fun j => B j := ⟨_, hs.le o, fun j =>
      (abs_le_abs_of_nonneg (Rat.cast_nonneg.2 (good j).2.2.1) (Rat.cast_le.2 (good j).2.2.2.1)).trans (hsLe _)⟩
    exact periodPolygonBound_poly (hn.toPoly.le o) ((periodCalibration_poly hp hn).le o) (hN.le o) (hδ.le o) (hM.le o) (hΘ.le o).rat_natCast hP hB slack' hg
      (PolyU.of_bd hm ((hD.bd.le o).of_le fun j => (good j).2.2.2.2.2))
      (fun j => (ok (π₀ j)).two_le) (fun j => (ok (π₀ j)).1) height

end PrimeFiltration.OneField
