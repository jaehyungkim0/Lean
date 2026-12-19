import PrimeFiltration.PeriodTowerBaseCost
import PrimeFiltration.TableWrittenPlane
import PrimeFiltration.PeriodImprovementTrialProb

namespace PrimeFiltration

open QL QL.RankTwo QL.Tower Matrix Module NumberField OneField RankOne

/-- Evaluate the exact rational Gram at the bottom of the field tower. -/
def smoothTowerBaseGram {n : ℕ} (T : Fin n → Fin n → Fin n → ℚ) (one : Fin n → ℚ)
    (q : WrittenShearQuery n) : Matrix (Fin 2) (Fin 2) ℚ :=
  (tableWrittenPlaneGram T one q.1 q.2.1).map (periodNormalizedTrace T)

noncomputable def smoothTowerBase {n : ℕ} (T : Fin n → Fin n → Fin n → ℚ) (one : Fin n → ℚ)
    (q : WrittenShearQuery n) : Alg SamplingAndCoins (WrittenPlaneReply n) :=
  let G := smoothTowerBaseGram T one q
  (gaussReduce G).bind fun b => Alg.pure (tableBaseReply one q.2.2 G b)

theorem smoothTowerBaseGram_eq {n : ℕ} {K : Type} [Field K] [NumberField K]
    {F : IntermediateField ℚ K} {θ : Basis (Fin n) ℚ F} {T : Fin n → Fin n → Fin n → ℚ}
    (hT : IsMultiplicationTable θ T) (one : Fin n → ℚ) (hOne : θ.equivFun.symm one = 1)
    (Θ : ℕ) (pol : IsPow2 (Θ : ℚ)) (t : Fin n → ℚ) :
    smoothTowerBaseGram T one (writtenImprovementPlaneQuery Θ t) =
        (writtenImprovementPlaneRead θ Θ pol t).gram.map tr := by
  unfold smoothTowerBaseGram
  let w := writtenImprovementPlaneQuery Θ t
  let q := writtenImprovementPlaneRead θ Θ pol t
  change (tableWrittenPlaneGram T one w.1 w.2.1).map (periodNormalizedTrace T) = q.gram.map tr
  rw [← show (tableWrittenPlaneGram T one w.1 w.2.1).map θ.equivFun.symm = q.gram from
    tableWrittenPlaneGram_eq hT one hOne w.1 w.2.1, Matrix.map_map]
  apply Matrix.ext
  intro i j
  apply periodNormalizedTrace_eq_of_table hT

theorem smoothTowerBase_sure {n : ℕ} {K : Type} [Field K] [NumberField K]
    {F : IntermediateField ℚ K} [IsTotallyReal F] {θ : Basis (Fin n) ℚ F}
    {T : Fin n → Fin n → Fin n → ℚ}
    (hT : IsMultiplicationTable θ T) (one : Fin n → ℚ) (hOne : θ.equivFun.symm one = 1)
    (dim : finrank ℚ F = 1) (Θ : ℕ) (pol : IsPow2 (Θ : ℚ)) (t : Fin n → ℚ) :
    (smoothTowerBase T one (writtenImprovementPlaneQuery Θ t)).Sure ⊤
      (WrittenPlaneReply.Correct θ Θ pol 6 t) := by
  unfold smoothTowerBase
  rw [smoothTowerBaseGram_eq hT one hOne Θ pol t]
  exact tableBase_sure_of_gram dim Θ pol t one hOne

theorem smoothTowerBase_feas {Γ : Ctx} {ans : Γ.ι → AllowedAnswers SamplingAndCoins}
    {n : Γ.ι → ℕ} {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {one : ∀ i, Fin (n i) → ℚ} {q : ∀ i, WrittenShearQuery (n i)}
    (hn : PolyU Γ n) (hT : Poly Γ T) (ho : Poly Γ one) (hq : Poly Γ q)
    (hp : ∀ i, (smoothTowerBaseGram (T i) (one i) (q i)).PosDef) :
    Feas Γ ans fun i => smoothTowerBase (T i) (one i) (q i) := by
  let G i := smoothTowerBaseGram (T i) (one i) (q i)
  have hG : Poly Γ G := (tableWrittenPlaneGram_poly hn hT ho hq.fst hq.snd.fst).matrix_map
    (periodNormalizedTrace_poly hn.toPoly.weaken hT.weaken Poly.var)
  unfold smoothTowerBase
  apply (periodGaussReduce_feas hG hp).bind
  apply Feas.pure
  let Δ := Γ.ext (fun _ => Pair) (fun i b => (gaussReduce (G i)).Out (ans i) b)
  have b : Poly Δ (fun i => i.2.1) := Poly.var
  have slope := (b.fst.app (Poly.const (0 : Fin 2))).rat_intCast.rat_div
    (b.fst.app (Poly.const (1 : Fin 2))).rat_intCast
  unfold tableBaseReply
  refine Poly.ite' ((val.poly hG.weaken Poly.var.fst Poly.var.fst).rat_lt hq.snd.snd.weaken.rat_inv) ?_ ?_
  · apply Poly.inr
    apply Poly.lam (PolyEnum.fin hn.weaken)
    exact slope.weaken.rat_mul (ho.weaken.weaken.app Poly.var)
  · apply Poly.inl
    apply (roundedForm.poly ((Poly.const 4).rat_mul hq.snd.snd.weaken) hG.weaken Poly.var).matrix_map
    apply Poly.lam (PolyEnum.fin hn.weaken.weaken)
    exact Poly.var.weaken.rat_intCast.rat_mul (ho.weaken.weaken.weaken.app Poly.var)

end PrimeFiltration
