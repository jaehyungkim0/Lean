import PrimeFiltration.PeriodTowerSemantics
import PrimeFiltration.PeriodTowerBaseCost

namespace PrimeFiltration.OneField

open QL QL.RankTwo QL.Tower Module NumberField
open scoped ENNReal

/-- At degree one, the single period is minus one. Its multiplication
table is therefore a constant, computable without enumerating the conductor. -/
theorem periodTowerBase_table {q : PeriodTowerPlaneData} (h : q.Valid) (one : q.1 = 1) :
    periodMultiplicationTable q.conductor (fun i => (q.cells h i).image ZMod.val) =
      fun _ _ _ => -1 := by
  let : Fact q.conductor.Prime := periodTowerDataPrime h
  let B := q.basis h
  let hz := IsCyclotomicExtension.zeta_spec q.conductor ℚ (CyclotomicField q.conductor ℚ)
  let pres := periodTowerData_presentation h
  have idx : Subsingleton (Fin q.1) := by rw [one]; infer_instance
  have basis (i : Fin q.1) : B i = -1 := by
    have e : (fun _ : Fin q.1 => (-1 : ℚ)) = fun j => if j = i then -1 else 0 := by
      funext j
      rw [ite_eq_left (idx.elim j i)]
    have o : (fun j : Fin q.1 => if j = i then (-1 : ℚ) else 0) = B.equivFun (-B i) := by
      funext j
      rw [idx.elim j i,ite_eq_left rfl,map_neg,Pi.neg_apply,B.equivFun_apply,B.repr_self,Finsupp.single_eq_same]
    have t := decode_periodOne hz pres
    rw [e,o,LinearEquiv.symm_apply_apply] at t
    exact neg_eq_iff_eq_neg.1 t
  funext i j k
  rw [periodMultiplicationTable_eq hz pres (periodTowerData_size h)]
  change B.repr (B j * B k) i = -1
  rw [basis j,basis k,neg_mul_neg,one_mul]
  exact (congrFun (B.equivFun.apply_symm_apply _ |>.symm.trans
    (congrArg B.equivFun (decode_periodOne hz pres))) i).symm

noncomputable def periodTowerCanonicalBase (q : PeriodTowerQuery 0) :
    Alg SamplingAndCoins (WrittenPlaneReply q.1.1) :=
  periodTowerBase (fun _ _ _ => -1) q.1.query

theorem periodTowerCanonicalBase_pos (q : PeriodTowerQuery 0) :
    (periodBaseTraceGram (fun _ _ _ => -1) q.1.query).PosDef := by
  let w := q.1
  let h := q.2.1
  let : Fact w.conductor.Prime := periodTowerDataPrime h
  let : IsTotallyReal (w.field h) := periodTowerDataReal h
  have n := (periodTowerDepth_zero h.degree_pos).1 q.2.2
  have hn : finrank ℚ (w.field h) = 1 := by
    rw [finrank_eq_card_basis (w.basis h),Fintype.card_fin,n]
  rw [← periodTowerBase_table h n]
  exact (periodBaseTraceGram_spec
    (IsCyclotomicExtension.zeta_spec w.conductor ℚ (CyclotomicField w.conductor ℚ))
    (periodTowerData_presentation h) (periodTowerData_size h) w.scale h.dyadic w.shear).symm ▸
      posDef_gram hn (writtenImprovementPlaneRead (w.basis h) w.scale h.dyadic w.shear)

theorem periodTowerCanonicalBase_feas {Γ : Ctx} {q : Γ.ι → PeriodTowerQuery 0}
    {ans : Γ.ι → AllowedAnswers SamplingAndCoins} (hq : Poly Γ fun i => (q i).1) :
    Feas Γ ans fun i => periodTowerCanonicalBase (q i) := by
  have hn := periodTowerPlaneData_degree_poly hq
  have hT : Poly Γ fun i => (fun _ _ _ : Fin ((q i).1.1) => (-1 : ℚ)) :=
    Poly.lam (PolyEnum.fin hn) (Poly.lam (PolyEnum.fin hn.weaken)
      (Poly.lam (PolyEnum.fin hn.weaken.weaken) (Poly.const _)))
  exact periodTowerBase_feas hn hT (periodTowerPlaneData_query_poly hq)
    (fun i => periodTowerCanonicalBase_pos (q i))

theorem periodTowerCanonicalBase_events (q : PeriodTowerQuery 0) (L : Laws SamplingAndCoins) :
    (periodTowerCanonicalBase q).events L ≤ 2 * bits (periodBaseTraceGram (fun _ _ _ => -1) q.1.query) + 3 :=
  periodTowerBase_events _ _ (periodTowerCanonicalBase_pos q) L

theorem periodTowerCanonicalBase_sure (q : PeriodTowerQuery 0) :
    (periodTowerCanonicalBase q).Sure ⊤ (periodTowerCorrect 0 q) := by
  let w := q.1
  let h := q.2.1
  let : Fact w.conductor.Prime := periodTowerDataPrime h
  let : IsTotallyReal (w.field h) := periodTowerDataReal h
  let θ := w.basis h
  let g := writtenImprovementPlaneRead θ w.scale h.dyadic w.shear
  have n := (periodTowerDepth_zero h.degree_pos).1 q.2.2
  have hn : finrank ℚ (w.field h) = 1 := by
    rw [finrank_eq_card_basis θ,Fintype.card_fin,n]
  have result := periodTowerBase_sure
    (IsCyclotomicExtension.zeta_spec w.conductor ℚ (CyclotomicField w.conductor ℚ))
    (periodTowerData_presentation h) (periodTowerData_size h) hn w.scale h.dyadic w.shear
  dsimp only at result
  have six : 6 ≤ (periodTowerQuality w.conductor (periodTowerPrimeBound w.conductor) : ℚ) := by
    exact_mod_cast (show 6 ≤ periodTowerQuality w.conductor (periodTowerPrimeBound w.conductor) from by
      unfold periodTowerQuality
      have a := Nat.pow_pos (n := 40) h.prime.pos
      have b := Nat.two_pow_pos (352 * periodTowerPrimeBound w.conductor ^ 2)
      exact (show 6 ≤ 2^224 by decide).trans
        ((Nat.le_mul_of_pos_right _ a).trans (Nat.le_mul_of_pos_right _ b)))
  unfold periodTowerCanonicalBase
  rw [← periodTowerBase_table h n]
  refine result.mono fun a correct => ?_
  cases a with
  | inr z => exact correct
  | inl H =>
    change g.IsForm 6 _ at correct
    refine ⟨correct.integral,correct.lower,correct.upper.trans ?_⟩
    exact (totPos_gram g.r_pos g.t).smul_mono (mul_le_mul_of_nonneg_right six (zero_le_one.trans g.one_le_x))

end PrimeFiltration.OneField
