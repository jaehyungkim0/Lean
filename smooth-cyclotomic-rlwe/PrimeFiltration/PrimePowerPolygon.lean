import PrimeFiltration.PeriodPolygonBound

namespace PrimeFiltration

open QL QL.P01 QL.Approx QL.Boot Matrix Module NumberField OneField Real

variable {n δ : ℕ} {F : Type} [Field F] [NumberField F]
    {θ : Basis (Fin n) ℚ F} {T : Fin n → Fin n → Fin n → ℚ}

variable [IsTotallyReal F]

set_option maxHeartbeats 2100000 in
theorem writtenDegreePolygon_heightAt_of_table (hT : IsMultiplicationTable θ T)
    (hD : writtenPeriodDiscriminant T = (NumberField.discr F : ℚ))
    (x : WrittenLattice n δ) (U : LatData F (Fin δ)) (hx : IsEncodingOf θ x U.lat)
    (W : List (WrittenSaturated θ U.lat)) (h₀ : ⊥ ∈ chainOf WrittenSaturated.read W)
    (h₁ : ⊤ ∈ chainOf WrittenSaturated.read W) {g : ℕ} (hg : g < δ) :
    heightAt n (writtenDegreeCorners T x.2 (W.map Subtype.val)) g =
      U.lat.degree.polygonOf (chainOf WrittenSaturated.read W) g := by
  classical
  let P := writtenDegreeCorners T x.2 (W.map Subtype.val)
  let D := U.lat.degree
  let S := chainOf WrittenSaturated.read W
  let point (Y : WrittenSaturated θ U.lat) := writtenDegreePoint T x.2 Y.1
  have hn : 0 < n := by rw [← Fintype.card_fin n, ← finrank_eq_card_basis θ]; exact finrank_pos
  have hNr : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have rk (Y : WrittenSaturated θ U.lat) : (point Y).1 = D.rk Y.read :=
    (writtenDegreePoint_spec_of_table hT hD x U.lat hx Y).1
  have deg (Y : WrittenSaturated θ U.lat) :
      ((point Y).2 : ℝ) = Real.exp (-(2*n*D.deg Y.read)) :=
    (writtenDegreePoint_spec_of_table hT hD x U.lat hx Y).2
  have mem (q : ℕ × ℚ) :
      q ∈ P ↔ ∃ Y ∈ W, D.OnVertex S Y.read ∧ q = point Y :=
    writtenDegreeCorners_spec_of_table hT hD x U.lat hx W h₀ h₁ q
  have bot : D.OnVertex S ⊥ := ⟨.inl D.rk_bot, by rw [D.rk_bot, D.deg_bot, D.polygonOf_zero h₀ h₁]⟩
  have top : D.OnVertex S ⊤ := ⟨.inr (.inl rfl), (D.polygonOf_top h₀ h₁).symm⟩
  obtain ⟨Y₀, hy₀, read₀⟩ := mem_chainOf.1 h₀
  obtain ⟨Y₁, hy₁, read₁⟩ := mem_chainOf.1 h₁
  have low : point Y₀ ∈ P.filter (·.1 ≤ g) := by
    refine List.mem_filter.2 ⟨(mem _).2 ⟨Y₀,hy₀,read₀ ▸ bot,rfl⟩, decide_eq_true ?_⟩
    rw [rk,read₀,D.rk_bot]
    exact Nat.zero_le _
  have high : point Y₁ ∈ P.filter (g < ·.1) := by
    refine List.mem_filter.2 ⟨(mem _).2 ⟨Y₁,hy₁,read₁ ▸ top,rfl⟩, decide_eq_true ?_⟩
    rw [rk,read₁]
    change g < U.lat.rank
    rwa [U.lat.rk_fin]
  obtain ⟨q, hq, getQ, maxQ⟩ := List.exists_argmax Prod.fst (List.ne_nil_of_mem low)
  obtain ⟨r, hr, getR, minR⟩ := List.exists_argmin Prod.fst (List.ne_nil_of_mem high)
  obtain ⟨qP,qg⟩ := List.mem_filter.1 hq
  obtain ⟨rP,gr⟩ := List.mem_filter.1 hr
  obtain ⟨Y,hY,Yvertex,rfl⟩ := (mem q).1 qP
  obtain ⟨Z,hZ,Zvertex,rfl⟩ := (mem r).1 rP
  have lo : D.rk Y.read ≤ g := (rk Y) ▸ of_decide_eq_true qg
  have hi : g < D.rk Z.read := (rk Z) ▸ of_decide_eq_true gr
  have between (w : U.lat.Saturated) (hw : w ∈ S) (vertex : D.OnVertex S w) :
      D.rk w ≤ D.rk Y.read ∨ D.rk Z.read ≤ D.rk w := by
    obtain ⟨A,hA,rfl⟩ := mem_chainOf.1 hw
    have avail : point A ∈ P := (mem _).2 ⟨A,hA,vertex,rfl⟩
    rcases le_or_gt (D.rk A.read) g with h|h
    · left
      have cmp := maxQ _ (List.mem_filter.2 ⟨avail,decide_eq_true ((rk A).symm ▸ h)⟩)
      simpa only [rk] using cmp
    · right
      have cmp := minR _ (List.mem_filter.2 ⟨avail,decide_eq_true ((rk A).symm ▸ h)⟩)
      simpa only [rk] using cmp
  have val := D.polygonOf_eq_of_onVertex h₀ h₁ Yvertex Zvertex between lo hi.le
  have gap : 0 < (D.rk Z.read : ℝ)-D.rk Y.read := sub_pos.2 (by exact_mod_cast lo.trans_lt hi)
  have eqQ : lastLe P g = point Y := by rw [lastLe,getQ]; rfl
  have eqR : firstGt P g = point Z := by rw [firstGt,getR]; rfl
  change heightAt n P g = D.polygonOf S g
  apply mul_left_cancel₀ gap.ne'
  refine Eq.trans ?_ val.symm
  simp only [heightAt,eqQ,eqR,deg Y,deg Z,Real.log_exp,rk Y,rk Z]
  push_cast
  field_simp [hNr.ne', gap.ne']
  ring

theorem periodPolygonBound_near_of_table [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]
    {N : ℕ} {η : ℝ} {Θ : ℚ} (P : Setting Const.boot N δ η) (calibration : P.cQ = 22 * log Θ)
    (hT : IsMultiplicationTable θ T)
    (hD : writtenPeriodDiscriminant T = (NumberField.discr F : ℚ))
    (x : WrittenLattice n δ) (U : LatData F (Fin δ)) (hx : IsEncodingOf θ x U.lat)
    (W : List (WrittenSaturated θ U.lat)) (a : ℚ) (g m : ℕ)
    (h₀ : ⊥ ∈ chainOf WrittenSaturated.read W)
    (h₁ : ⊤ ∈ chainOf WrittenSaturated.read W) (hg : g < δ) :
    Near (periodPolygonBound n N δ P.M Θ (writtenDegreeCorners T x.2 (W.map Subtype.val)) a g m)
      (exp (P.B (U.lat.degree.polygonOf (chainOf WrittenSaturated.read W)) a g m - P.cQ - 2)) := by
  unfold periodPolygonBound
  have eq : periodPolygonExponent n N δ P.M Θ (writtenDegreeCorners T x.2 (W.map Subtype.val)) a g m =
      P.B (U.lat.degree.polygonOf (chainOf WrittenSaturated.read W)) a g m - P.cQ - 2 := by
    rw [periodPolygonExponent, writtenDegreePolygon_heightAt_of_table hT hD x U hx W h₀ h₁ hg,
      calibration]
    rfl
  let y := periodPolygonExponent n N δ P.M Θ
    (writtenDegreeCorners T x.2 (W.map Subtype.val)) a g m
  have near : Near (simeq (exp y)) (exp y) := simeq_spec (exp_pos y)
  exact ⟨near.pow, (le_of_eq (congrArg exp eq).symm).trans near.le,
    near.le_four.trans_eq (congrArg (fun t => 4 * exp t) eq)⟩

end PrimeFiltration
