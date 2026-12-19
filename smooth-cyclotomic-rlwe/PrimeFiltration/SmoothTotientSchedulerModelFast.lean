import PrimeFiltration.TableWeylFine
import PrimeFiltration.TableShapeKitFast
import PrimeFiltration.TableTermCost
import PrimeFiltration.TableDegreeUpperCost
import PrimeFiltration.SmoothTotientSchedulerCycles
import PrimeFiltration.SmoothTotientSchedulerSettingCost
import PrimeFiltration.PeriodPolygonRankBounds
import PrimeFiltration.PeriodSchedulerSettingCost
import QL.P01.Counts.Sizes.Approx

namespace PrimeFiltration

open QL QL.P01 QL.Approx QL.Shape QL.Boot Matrix Module NumberField Real OneField

-- The left counter in Proposition D.4 depends on the rank and slack.
private theorem smoothSchedulerLeft_bounded {Γ : Ctx} {N δ : Γ.ι → ℕ} {η A₀ : Γ.ι → ℚ}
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
theorem smoothSchedulerModel_exists_fast
    {Γ : Ctx} {p N n δ : Γ.ι → ℕ} {η A₀ : Γ.ι → ℚ}
    {K : Γ.ι → Type} [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    {F : ∀ i, IntermediateField ℚ (K i)} [∀ i, IsTotallyReal (F i)]
    {θ : ∀ i, Basis (Fin (n i+1)) ℚ (F i)}
    {T : ∀ i, Fin (n i+1) → Fin (n i+1) → Fin (n i+1) → ℚ} {one : ∀ i, Fin (n i+1) → ℚ}
    {U : ∀ i, LatData (F i) (Fin (δ i))}
    {x : ∀ i, WrittenLattice (n i+1) (δ i)}
    (hn : PolyU Γ n) (hδ : PolyU Γ δ) (hp : Poly Γ p) (hN : Poly Γ N) (hx : Poly Γ x)
    (hη : Poly Γ η) (hA₀ : Poly Γ A₀) (hA' : PBdR Γ fun i => A₀ i)
    (hT : Poly Γ T) (ho : Poly Γ one)
    (ht : ∀ i, IsMultiplicationTable (θ i) (T i))
    (unit : ∀ i, (θ i).equivFun.symm (one i) = 1)
    (B₀ : ∀ i, Basis (Fin (n i+1)) ℤ (𝓞 (F i))) (hB₀ : ∀ i j, (B₀ i j : F i) = θ i j)
    (row : ∀ i (v : Place (F i)), ∑ j, |v (θ i j)| ≤ (((n i+1)*p i : ℕ) : ℝ))
    (enc : ∀ i, IsEncodingOf (θ i) (x i) (U i).lat) (v₀ : ∀ i, Place (F i))
    (ok : ∀ i, ParOk (N i, δ i, η i))
    (space : Roomy Γ δ fun i => (setting (ok i)).D) :
    let P i := setting (ok i)
    let X i := smoothSchedulerComparisonModel (p := p i) (P i) rfl (row i) (B₀ i) (hB₀ i)
      (ht i) (one i) (unit i) (U i) (x i) (enc i) (v₀ i)
    ∃ y : Γ.ι → ℕ, PBd Γ y ∧
      Model.Fast Γ X (fun i => TableSchedulerTrim ((n i+1)*p i) (T i) (one i) (x i)) A₀ (fun i => y i) := by
  intro P X
  let Θ i := thetaOf (N i) (δ i) (P i).D
  have hn' := hn.un_add (Poly.un_const 1)
  have hw := hn'.toPoly.nat_mul hp
  let corner (i : Γ.ι) (W : List (WrittenSaturated (θ i) (U i).lat)) :=
    writtenDegreeCorners (T i) (x i).2 (W.map Subtype.val)
  let R i := tableShapeKit ((n i+1)*p i) (T i) (one i) (x i) (WrittenSaturated (θ i) (U i).lat)
    WrittenSaturated.rank (corner i) (periodPolygonBound (n i+1) (N i) (δ i) (P i).M (Θ i))
  obtain ⟨hM,hD,_,hΘ⟩ := smoothSchedulerSetting_poly hN hδ hη ok space
  have hNB : PBd Γ N := hD.bd.of_le fun i => schedulerDegree_le_settingD (ok i)
  have hR : Kit.Fast Γ R :=
    tableShapeKit_fast hw hn' hδ hT ho hx (space.of_le fun i => by
      unfold room
      gcongr
      omega) (fun o _ hY => writtenSaturated_rank_poly (hn'.toPoly.le o) hY)
  obtain ⟨ϖ,hϖ,degree⟩ := writtenTableDegree_upper hn' hδ hx hT ht B₀ hB₀ enc
  obtain ⟨slack,hs,hsLe⟩ := hA'
  have hθ₀ : PBdR Γ fun i => theta0 (N i) := PBdR.theta0 hNB (fun i => (P i).one_le_N)
  have hC : PBdR Γ fun i => (P i).c (P i).D := PBdR.cErr hNB (fun i => (P i).one_le_N) hδ.bd hD.bd
  have hZ : PBdR Γ fun i => (P i).z (P i).D := PBdR.zErr hδ.bd hD.bd
  have ceiling : PBdR Γ fun i => (X i).ceiling (A₀ i) (ϖ i) := by
    poly [Model.ceiling, cphi, hθ₀, hC, hZ, hϖ, show PBdR Γ (fun i => (A₀ i : ℝ)) from ⟨slack,hs,hsLe⟩]
  let y i := ⌈(X i).ceiling (A₀ i) (ϖ i)⌉₊
  have hy : PBd Γ y := ceiling.ceil
  have fine := tableWeylFine_small hn'.weaken hδ.weaken hw.weaken hx.weaken hy.weaken
    (space.index hδ hD) hT.weaken ho.weaken (fun j => ht j.1) (fun j => unit j.1)
    (fun j => B₀ j.1) (fun j => hB₀ j.1) (fun j => enc j.1) (fun j => v₀ j.1)
  have term := writtenTableTerm_small hn' hδ hx hT ht B₀ hB₀ enc
  refine ⟨y,hy, {
    kit := hR
    M := hM
    D := hD
    room := space
    eta := hη
    left := smoothSchedulerLeft_bounded (P := P) hη hA₀ hδ.bd
    tame := ?_
    fine := fine.mono fun _ _ h => ⟨h.maj,h.tidy,h.le⟩
    term := term
    polygon := ?_
    sum := ?_ }⟩
  · intro i
    refine ⟨?_, fun _ => by change Real.log ((0 : ℚ) : ℝ) ≤ 0; simp,
      ϖ i, Nat.cast_nonneg _, ?_, Nat.le_ceil _⟩
    · intro ν c hc
      change TableSchedulerTrim ((n i+1)*p i) (T i) (one i) (x i) ν ((R i).normal c)
      rw [tableShapeKit_normal]
      exact tableWeylDyadicNormalize_tidy ((n i+1)*p i) (T i) (one i) (x i) ν c hc.s_pos
    · intro g hg
      exact (U i).lat.degree.polygon_le (u := fun _ => ϖ i) (fun _ _ => (two_mul _).ge) (degree i)
        (hg.trans (X i).rk_top.ge)
  · intro Δ π₀ o S hS ans W hW
    exact Feas.step _ (writtenDegreeCorners_poly (hn'.le o) (hδ.le o) (hT.le o) (hx.le o).snd
      (hW.list_map Poly.var.val))
  · intro Δ π₀ o W B g m hP hB hg hm good
    have gBd := (hδ.bd.le o).of_le fun j => (good j).2.2.2.2.1.le
    have height := periodPolygonHeight_bounded_of_rank (n := fun j => n (π₀ j)+1) hP hg gBd (hδ.bd.le o) fun j a mem => by
      have eq : (R (π₀ j)).polygon (W j) = corner (π₀ j) (W j) :=
        (Alg.Plain.step (S := noInterface)).value_eq _
      have m : a ∈ corner (π₀ j) (W j) := eq ▸ mem
      exact writtenDegreeCorners_rank_le (T (π₀ j)) (x (π₀ j)) (W j) a m
    have slack' : PBdR Δ fun j => B j := ⟨_, hs.le o, fun j =>
      (abs_le_abs_of_nonneg (Rat.cast_nonneg.2 (good j).2.2.1) (Rat.cast_le.2 (good j).2.2.2.1)).trans (hsLe _)⟩
    exact periodPolygonBound_poly (hn'.toPoly.le o) (hN.le o) (hNB.le o) (hδ.le o) (hM.le o) (hΘ.toPoly.le o).rat_natCast hP hB slack' hg
      (PolyU.of_bd hm ((hD.bd.le o).of_le fun j => (good j).2.2.2.2.2))
      (fun j => (ok (π₀ j)).two_le) (fun j => (ok (π₀ j)).1) height

end PrimeFiltration
