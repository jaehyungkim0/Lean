import PrimeFiltration.PeriodTowerLineReply
import PrimeFiltration.PeriodLineSamplerWrite
import QL.P01.RankTwo.Base

namespace PrimeFiltration.OneField

open PrimeFiltration.RankOne
open QL QL.RankTwo QL.Tower Matrix Module NumberField

/-- Rational trace Gram read by the degree-one Gauss reduction. -/
def periodBaseTraceGram {n : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (q : WrittenShearQuery n) : Matrix (Fin 2) (Fin 2) ℚ :=
  (writtenShearGram T q.1 q.2.1).map (periodNormalizedTrace T)

/-- Write the form or normalized line produced by a reduced rational basis. -/
def periodBaseReply (n : ℕ) (x : ℚ) (G : Matrix (Fin 2) (Fin 2) ℚ) (b : Pair) :
    Matrix (Fin 2) (Fin 2) (Fin n → ℚ) ⊕ (Fin n → ℚ) :=
  if val G b.1 b.1 < x⁻¹ then
    .inr fun _ => -((b.1 0 : ℚ) / (b.1 1 : ℚ))
  else
    .inl <| (roundedForm (4*x) G b).map fun z _ => -(z : ℚ)

/-- The rational base is the pinned Gauss reduction followed by a written reply. -/
noncomputable def periodTowerBase {n : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (q : WrittenShearQuery n) :
    Alg SamplingAndCoins (Matrix (Fin 2) (Fin 2) (Fin n → ℚ) ⊕ (Fin n → ℚ)) :=
  let G := periodBaseTraceGram T q
  (gaussReduce G).bind fun b => Alg.pure (periodBaseReply n q.2.2 G b)

/-- Solve the rational plane for a given rational Gram, with the reply
written using the supplied field-coordinate unit. -/
noncomputable def tableBaseReply {n : ℕ} (one : Fin n → ℚ) (x : ℚ)
    (G : Matrix (Fin 2) (Fin 2) ℚ) (b : Pair) :
    Matrix (Fin 2) (Fin 2) (Fin n → ℚ) ⊕ (Fin n → ℚ) :=
  if val G b.1 b.1 < x⁻¹ then
    .inr (((b.1 0 : ℚ) / (b.1 1 : ℚ)) • one)
  else
    .inl ((roundedForm (4*x) G b).map fun z => (z : ℚ) • one)

variable {p n : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K} [IsTotallyReal F]
    {θ : Basis (Fin n) ℚ F} {A : Fin n → Finset (ZMod p)}

omit [IsTotallyReal F] in
private theorem periodBaseConstant (hz : IsPrimitiveRoot ζ p)
    (pres : IsPeriodPresentation ζ F θ A) (s : ℚ) :
    θ.equivFun.symm (fun _ => -s) = (s : F) := by
  have e : (fun _ : Fin n => -s) = s • (fun _ => (-1 : ℚ)) := by
    funext i
    simp [Pi.smul_apply, smul_eq_mul]
  rw [e,map_smul,decode_periodOne hz pres,Rat.smul_def,mul_one]

omit [IsTotallyReal F] in
theorem periodBaseTraceGram_spec (hz : IsPrimitiveRoot ζ p)
    (pres : IsPeriodPresentation ζ F θ A) (size : ∀ i, (A i).card = finrank F K)
    (Θ : ℕ) (pol : IsPow2 (Θ : ℚ)) (t : Fin n → ℚ) :
    let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
    let q := writtenImprovementPlaneRead θ Θ pol t
    periodBaseTraceGram T (writtenImprovementPlaneQuery Θ t) = q.gram.map tr := by
  intro T q
  let w := writtenImprovementPlaneQuery Θ t
  have h : (writtenShearGram T w.1 w.2.1).map θ.equivFun.symm = q.gram :=
    writtenShearGram_eq hz pres size w.1 w.2.1
  rw [← h]
  apply Matrix.ext
  intro i j
  exact periodNormalizedTrace_eq hz pres size (writtenShearGram T w.1 w.2.1 i j)

omit [Fact p.Prime] [IsCyclotomicExtension {p} ℚ K] in
/-- Rational reduction over a degree-one field, with arbitrary written
coordinates of its unit. -/
theorem tableBase_sure_of_gram (hn : finrank ℚ F = 1)
    (Θ : ℕ) (pol : IsPow2 (Θ : ℚ)) (t one : Fin n → ℚ) (hOne : θ.equivFun.symm one = 1) :
    let q := writtenImprovementPlaneRead θ Θ pol t
    ((gaussReduce (q.gram.map tr)).bind fun b => Alg.pure (tableBaseReply one q.x (q.gram.map tr) b)).Sure ⊤
      (Sum.elim (fun H => q.IsForm 6 (H.map θ.equivFun.symm))
        (fun z => q.IsLine (Submodule.span F {![θ.equivFun.symm z, 1]}))) := by
  intro q
  refine (gaussReduce_sure (posDef_gram hn q)).bind fun b ⟨hb,hr⟩ => .pure ?_
  unfold tableBaseReply
  split_ifs with short
  · let y : Fin 2 → F := fun i => b.1 i
    have ynz : y ≠ 0 := fun e => hb.fst_ne_zero (funext fun i => by simpa [y] using congrFun e i)
    let S := Submodule.span F {y}
    obtain ⟨v⟩ : Nonempty (Place F) := inferInstance
    have e := sqAt_eq_val (h := q.lat.metric) hn (plane_over q.r_pos q.t) 1 v b.1
    simp only [one_mulVec, transpose_one, Matrix.one_mul, Matrix.mul_one] at e
    have less : q.lat.metric.squaredNormAt v y < (q.x : ℝ)⁻¹ := e.trans_lt (by exact_mod_cast short)
    have valid : q.IsLine S := by
      refine ⟨finrank_span_singleton ynz, ?_⟩
      calc
        q.kappa = -(1 / 2) * Real.log (q.x : ℝ)⁻¹ := by rw [Real.log_inv, Query.kappa]; ring
        _ < -(1 / 2) * Real.log (q.lat.metric.squaredNormAt v y) :=
          mul_lt_mul_of_neg_left (Real.log_lt_log (q.lat.metric.squaredNormAt_pos v ynz) less) (by norm_num)
        _ = _ := ((congrArg q.lat.metric.degree (cut_span_fst _ hb)).trans (deg_span hn _ ynz v)).symm
    have horizontal : 1 ≤ q.r := by
      have h : 0 < Θ := by exact_mod_cast pol.pos
      change (1 : ℚ) ≤ ((Θ^11 : ℕ) : ℚ)
      exact_mod_cast Nat.pow_pos (n := 11) h
    have norm := (periodQuery_line_slope q horizontal S valid (Submodule.mem_span_singleton_self y) ynz).2
    change q.IsLine (Submodule.span F {![θ.equivFun.symm (((b.1 0 : ℚ)/(b.1 1 : ℚ)) • one),1]})
    rw [map_smul, Rat.smul_def, hOne, mul_one]
    simpa only [Rat.cast_div, Rat.cast_intCast] using norm
  · change q.IsForm 6 (((roundedForm (4*q.x) (q.gram.map tr) b).map
      fun z => (z : ℚ) • one).map θ.equivFun.symm)
    have form : (((roundedForm (4*q.x) (q.gram.map tr) b).map
        fun z => (z : ℚ) • one).map θ.equivFun.symm) =
        (roundedForm (4*q.x) (q.gram.map tr) b).map (↑) := by
      apply Matrix.ext
      intro i j
      simp only [Matrix.map_apply, map_smul, Rat.smul_def, hOne, mul_one, Rat.cast_intCast]
    rw [form]
    obtain ⟨integral,lower,upper⟩ := roundedForm_spec hn q hb hr (not_lt.1 short) rfl
    have pos := totPos_gram q.r_pos q.t
    have one_le := q.one_le_x
    exact ⟨integral, (pos.smul_mono (by linarith)).trans lower, upper⟩

omit [Fact p.Prime] [IsCyclotomicExtension {p} ℚ K] in
/-- The rational base reduction only depends on the trace Gram and on
how rational constants are written in the degree-one basis. -/
theorem periodTowerBase_sure_of_gram
    (T : Fin n → Fin n → Fin n → ℚ) (hn : finrank ℚ F = 1)
    (Θ : ℕ) (pol : IsPow2 (Θ : ℚ)) (t : Fin n → ℚ)
    (hConstant : ∀ s : ℚ, θ.equivFun.symm (fun _ => -s) = (s : F))
    (hGram : periodBaseTraceGram T (writtenImprovementPlaneQuery Θ t) =
      (writtenImprovementPlaneRead θ Θ pol t).gram.map tr) :
    let q := writtenImprovementPlaneRead θ Θ pol t
    (periodTowerBase T (writtenImprovementPlaneQuery Θ t)).Sure ⊤
      (Sum.elim (fun H => q.IsForm 6 (H.map θ.equivFun.symm))
        (fun z => q.IsLine (Submodule.span F {![θ.equivFun.symm z, 1]}))) := by
  intro q
  let w := writtenImprovementPlaneQuery Θ t
  have gram := hGram
  change periodBaseTraceGram T w = q.gram.map tr at gram
  unfold periodTowerBase
  rw [gram]
  change ((gaussReduce (q.gram.map tr)).bind fun b => Alg.pure (periodBaseReply n q.x (q.gram.map tr) b)).Sure ⊤ _
  have unit := hConstant 1
  have eq (s : ℚ) : s • (fun _ : Fin n => (-1 : ℚ)) = fun _ => -s := by
    funext i
    simp
  simpa only [tableBaseReply, periodBaseReply, eq, Rat.cast_one] using
    tableBase_sure_of_gram hn Θ pol t (fun _ => -1) (by simpa using unit)

/-- Every reply of the written base has the exact degree-one rank-two
semantics, with quality six. -/
theorem periodTowerBase_sure (hz : IsPrimitiveRoot ζ p)
    (pres : IsPeriodPresentation ζ F θ A) (size : ∀ i, (A i).card = finrank F K)
    (hn : finrank ℚ F = 1) (Θ : ℕ) (pol : IsPow2 (Θ : ℚ)) (t : Fin n → ℚ) :
    let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
    let q := writtenImprovementPlaneRead θ Θ pol t
    (periodTowerBase T (writtenImprovementPlaneQuery Θ t)).Sure ⊤
      (Sum.elim (fun H => q.IsForm 6 (H.map θ.equivFun.symm))
        (fun z => q.IsLine (Submodule.span F {![θ.equivFun.symm z, 1]}))) := by
  exact periodTowerBase_sure_of_gram _ hn Θ pol t
    (periodBaseConstant hz pres) (periodBaseTraceGram_spec hz pres size Θ pol t)

end PrimeFiltration.OneField
