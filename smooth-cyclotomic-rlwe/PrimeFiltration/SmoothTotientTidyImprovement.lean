import PrimeFiltration.SmoothTotientSchedulerImprovement
import PrimeFiltration.TableWeylTidy
import PrimeFiltration.PeriodTidyImprovement

namespace PrimeFiltration

open QL QL.P01 QL.Shape QL.Approx QL.Boot Matrix Module NumberField OneField
open scoped ENNReal

/-- Normalize a successful majorant reply. The branch with a certified
saturated subgroup keeps the original witness and coordinate group. -/
noncomputable def smoothTidyImprovementReply {n δ : ℕ} {F : Type} [Field F] [NumberField F]
    (θ : Basis (Fin n) ℚ F) (U : HermitianLattice F (Fin δ)) (m : ℕ)
    (table : Fin n → Fin n → Fin n → ℚ) (one : Fin n → ℚ) (x : WrittenLattice n δ) (ν : Shape δ)
    (a : WrittenImprovementOutput n (writtenShapeRank ν) δ) :
    Option (WrittenNormalizedMajorant n (writtenShapeRank ν) ⊕ WrittenSaturated θ U) :=
  (periodSchedulerImprovementReply θ U a).map (Sum.map (tableWeylDyadicNormalize m table one x ν) id)

/-- The raw descent uses a smaller oracle bound. For its local proof one
can lower only the cQ field of the setting, using the same shapes and weights. -/
private noncomputable def periodSmallerLoss {N δ : ℕ} {η : ℝ} (P : Setting Const.boot N δ η)
    (c : ℝ) (lo : 0 ≤ c) (hi : c ≤ P.cQ) : Setting Const.boot N δ η :=
  { P with cQ := c, cQ_nonneg := lo, cQ_le := hi.trans P.cQ_le }

variable {p n δ D Θ ω₀ : ℕ} [NeZero p] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ F}
    {table : Fin n → Fin n → Fin n → ℚ} [IsTotallyReal F]

set_option maxHeartbeats 3300000 in
theorem smoothTidyImprovement_abides [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]
    {N : ℕ} {η : ℚ} (P : Setting Const.boot N δ η) (calibration : P.cQ = 22 * Real.log (Θ : ℚ))
    (large : 2*ω₀ ≤ Θ) (sizeCall : 1 ≤ ω₀)
    (hz : IsPrimitiveRoot ζ p)
    (row : ∀ v : Place F, ∑ j, |v (θ j)| ≤ (((n*p : ℕ) : ℝ)))
    (B : Basis (Fin n) ℤ (𝓞 F)) (hB : ∀ i, (B i : F) = θ i)
    (D₀ : Matrix (Fin (hz.powerBasis ℚ).dim) (Fin n) ℚ)
    (cols : ∀ i, D₀.col i = (hz.powerBasis ℚ).basis.equivFun ((B i : F) : K))
    (short : ∀ (v : Place F) j, |v (B j : F)| ≤ p)
    (hT : IsMultiplicationTable θ table) (one : Fin n → ℚ) (hOne : θ.equivFun.symm one = 1)
    (U : LatData F (Fin δ)) (x : WrittenLattice n δ) (hx : IsEncodingOf θ x U.lat) (v₀ : Place F)
    {g j : ℕ} (hg : g ∈ Set.Ioo 0 δ)
    (init : WrittenNormalizedMajorant n (writtenShapeRank ((2*j) • ω δ g)))
    (children : (a : Pset δ g j) → WrittenNormalizedMajorant n (writtenShapeRank (nuOf g (2*j) a.1)))
    (target : ℚ) (budget : PeriodSchedulerImprovementBudget (n*p) n δ g j (writtenShapeRank ((2*j) • ω δ g)) ω₀)
    (count : (131072*n^3*p^2)^2 ≤ ω₀)
    {planeScale : ℚ} (lo : 1 ≤ planeScale) (hi : planeScale ≤ ω₀) (dyadic : IsPow2 (ω₀ : ℚ))
    (laws : Laws (writtenPlaneSig n)) (failure : ℝ)
    (plane : ∀ t, ∀ μ ∈ laws (writtenImprovementPlaneQuery ω₀ t),
      μ.prob {a | ¬WrittenPlaneReply.Correct θ ω₀ dyadic planeScale t a} ≤ failure)
    (accurate : failure ≤ 1/32)
    (topDim : writtenShapeRank ((2*j) • ω δ g)*n ≤ D)
    (subDim : ∀ a : Pset δ g j, writtenShapeRank (nuOf g (2*j) a.1)*n ≤ D)
    (answers : AllowedAnswers (WrittenImprovementSig n)) :
    let X := tableComputedShapeModel P calibration (m₁ := n*p) row B hB hT one hOne U x hx v₀
    let q := ⟨(g,j),init,children,target⟩
    X.DescOk q →
    let ν := (2*j) • ω δ g
    let raw := smoothSchedulerImprovementRaw hg p ω₀ D₀ table one x planeScale target init children
    let run := raw.bind fun a => Alg.step [] (a.bind (smoothTidyImprovementReply θ U.lat (n*p) table one x ν))
    run.Abides answers (WrittenImprovementCalls (n*p) ω₀ D)
      (fun out => ∀ a ∈ out, X.descTidy (fun ν => TableSchedulerTrim (n*p) table one x ν) q a) ∧
    run.prob (gauss.add laws) (· = none) ≤ 1/8 := by
  intro X q hIn ν raw run
  let : NeZero (n*p) := ⟨Nat.mul_ne_zero
    (by rw [← Fintype.card_fin n, ← finrank_eq_card_basis θ]; exact finrank_pos.ne') (NeZero.ne p)⟩
  have wPos : (0 : ℝ) < ω₀ := by exact_mod_cast sizeCall
  have gap : 22 * Real.log (ω₀ : ℝ) + 3 ≤ P.cQ := by
    rw [calibration, Rat.cast_natCast]
    have l : (2 : ℝ)*ω₀ ≤ Θ := by exact_mod_cast large
    have h := Real.log_le_log (mul_pos two_pos wPos) l
    rw [Real.log_mul two_ne_zero wPos.ne'] at h
    linarith only [h, Real.log_two_gt_d9]
  have sign : 0 ≤ 22 * Real.log (ω₀ : ℚ) := by
    push_cast
    exact mul_nonneg (by norm_num) (Real.log_nonneg (by exact_mod_cast sizeCall))
  let P' := periodSmallerLoss P (22 * Real.log (ω₀ : ℚ)) sign
    (by push_cast; linarith only [gap])
  have cQ : P'.cQ = 22 * Real.log (ω₀ : ℚ) := rfl
  let Y := tableComputedShapeModel P' cQ (m₁ := n*p) row B hB hT one hOne U x hx v₀
  have inY : Y.DescOk ⟨(g,j),init,children,target⟩ :=
    ⟨hIn.pos,hIn.lt,hIn.four_le,hIn.le,hIn.maj,hIn.pieces,hIn.pow,hIn.hyp⟩
  have rawSpec (ans) := smoothSchedulerImprovementRaw_spec P' cQ hz row B hB D₀ cols short hT one hOne U x hx v₀
    hg init children target budget count lo hi dyadic laws failure plane accurate topDim subDim ans inY
  let finish := smoothTidyImprovementReply θ U.lat (n*p) table one x ν
  have helper (ans) (a) (out : raw.Out ans (some a)) :
      ∃ b, finish a = some b ∧ X.descTidy (fun ν => TableSchedulerTrim (n*p) table one x ν) q b := by
    have good := (rawSpec ans).1.sure _ out a rfl
    cases a with
    | inl c =>
      obtain ⟨maj,log⟩ := good inY
      let c' := tableWeylDyadicNormalize (n*p) table one x ν c
      have norm := tableWeylDyadicNormalize_spec row hT one hOne x U hx v₀ ν c maj
      have tidy := tableWeylDyadicNormalize_tidy (n*p) table one x ν c maj.s_pos
      refine ⟨.inl c', rfl, fun _ => ⟨norm.1, ?_⟩, fun b eq => ?_⟩
      · have lgt : Real.log (c.2.2 : ℝ) ≤
            Real.log (target : ℝ) + 22 * Real.log (ω₀ : ℝ) := by
          change Real.log (c.2.2 : ℝ) ≤ Real.log (target : ℝ) + P'.cQ at log
          simpa only [cQ,Rat.cast_natCast] using log
        change (decodeWeylMajorant θ ⟨ν,c'⟩).2.logBound ≤ Real.log (target : ℝ) + P.cQ
        have hnorm : (decodeWeylMajorant θ ⟨ν,c'⟩).2.logBound ≤ Real.log (c.2.2 : ℝ) + 3 := norm.2
        exact hnorm.trans (by linarith only [gap,lgt])
      · obtain rfl : c' = b := Sum.inl.inj eq
        exact tidy
    | inr V =>
      obtain ⟨cert,result⟩ := good
      exact ⟨.inr ⟨V,cert⟩, by
        unfold finish smoothTidyImprovementReply
        rw [periodSchedulerImprovementReply_certified θ U.lat ⟨V,cert⟩]
        rfl, fun _ => result inY, fun _ e => by contradiction⟩
  refine ⟨⟨?_,(rawSpec answers).1.asks.bind fun _ _ => .step⟩,?_⟩
  · intro o out a ha
    obtain ⟨v,hv,step⟩ := Alg.out_bind.1 out
    have eq : o = v.bind finish := Alg.out_step.1 step
    cases v with
    | none => simp [eq] at ha
    | some b =>
      obtain ⟨d,hd,h⟩ := helper answers b hv
      have equal : a = d := Option.some.inj (ha.symm.trans (eq.trans hd))
      exact equal.symm ▸ h
  · change (raw.bind fun a => Alg.step [] (a.bind finish)).prob (gauss.add laws) (· = none) ≤ 1/8
    rw [Alg.prob_bind_step]
    refine (Alg.prob_mono (t := raw) (Q := (· = none)) ?_).trans (rawSpec answers).2
    intro a out h
    cases a with
    | none => rfl
    | some b =>
      obtain ⟨d,hd,_⟩ := helper (gauss.add laws).ans b out
      have bad : some d = none := hd.symm.trans h
      cases bad

end PrimeFiltration
