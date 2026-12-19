/- Gauss loop cost proof adapted from Anthropic, PBC, QL.P01.RankTwo.Base.
   Released under the Apache 2.0 license. -/
import PrimeFiltration.PeriodTowerBase
import QL.P01.Counts.Elementary.Numbers

namespace PrimeFiltration.OneField

open QL QL.RankTwo QL.Tower Matrix PrimeFiltration.RankOne
open Alg hiding val
open scoped ENNReal

theorem periodBaseTraceGram_poly {Γ : Ctx} {n : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {q : ∀ i, WrittenShearQuery (n i)} (hn : PolyU Γ n)
    (hT : Poly Γ T) (hq : Poly Γ q) :
    Poly Γ fun i => periodBaseTraceGram (T i) (q i) := by
  apply (writtenShearGram_poly hn hT hq.fst hq.snd.fst).matrix_map
  exact periodNormalizedTrace_poly hn.toPoly.weaken hT.weaken Poly.var

theorem periodBaseReply_poly {Γ : Ctx} {n : Γ.ι → ℕ} {x : Γ.ι → ℚ}
    {G : Γ.ι → Matrix (Fin 2) (Fin 2) ℚ} {b : Γ.ι → Pair}
    (hn : PolyU Γ n) (hx : Poly Γ x) (hG : Poly Γ G) (hb : Poly Γ b) :
    Poly Γ fun i => periodBaseReply (n i) (x i) (G i) (b i) := by
  unfold periodBaseReply
  refine Poly.ite' ((val.poly hG hb.fst hb.fst).rat_lt hx.rat_inv) ?_ ?_
  · apply Poly.inr
    apply Poly.lam (PolyEnum.fin hn)
    exact (hb.fst.weaken.app (Poly.const 0)).rat_intCast.rat_div
      (hb.fst.weaken.app (Poly.const 1)).rat_intCast |>.rat_neg
  · apply Poly.inl
    apply (roundedForm.poly ((Poly.const 4).rat_mul hx) hG hb).matrix_map
    apply Poly.lam (PolyEnum.fin hn.weaken)
    exact Poly.var.weaken.rat_intCast.rat_neg

private theorem periodGaussRound_feas {Γ : Ctx} {ans : Γ.ι → AllowedAnswers SamplingAndCoins}
    {G : Γ.ι → Matrix (Fin 2) (Fin 2) ℚ} {b : Γ.ι → Pair} (hG : Poly Γ G) (hb : Poly Γ b) :
    Feas Γ ans fun i => gaussRound (G i) (b i) := by
  have hx : Poly Γ fun i => val (G i) (b i).1 (b i).1 := val.poly hG hb.fst hb.fst
  exact .bind (.step _ (by poly)) (.pure (by poly))

open Classical in
private theorem periodGaussRound_eq (G : Matrix (Fin 2) (Fin 2) ℚ) (b : Pair) :
    let b₂ := b.2 - round (val G b.1 b.2 / val G b.1 b.1) • b.1
    (if val G b.1 b.1 ≤ val G b₂ b₂ then .inr (b.1, b₂) else .inl (b₂, b.1) : Pair ⊕ Pair) =
      if b.Exchanges G then .inl (gaussPass G b) else .inr (gaussPass G b) := by
  simp only [gaussPass, Pair.Exchanges, ← not_le, ite_not]
  split_ifs <;> rfl

/-- Gauss reduction has polynomial work per step when given a written
positive definite rational Gram. -/
theorem periodGaussReduce_feas {Γ : Ctx} {ans : Γ.ι → AllowedAnswers SamplingAndCoins}
    {G : Γ.ι → Matrix (Fin 2) (Fin 2) ℚ} (hG : Poly Γ G) (hp : ∀ i, (G i).PosDef) :
    Feas Γ ans fun i => gaussReduce (G i) := by
  have small := small_gauss hG hp
  refine .loop (.const _) (periodGaussRound_feas hG.weaken .var) (small.mono fun i b hb => ?_)
  refine hb.inv (I := fun b => ∃ l, b = (gaussPass (G i))^[l] _) ⟨0, rfl⟩
    fun a b' ⟨l, e⟩ o => ?_
  simp only [gaussRound, bind_eq, out_bind, out_step, exists_eq_left, pure_eq, out_pure] at o
  rw [periodGaussRound_eq] at o
  split_ifs at o
  exact ⟨l + 1, by rw [Function.iterate_succ_apply', ← e, Sum.inl.inj o]⟩

/-- The written rational oracle has polynomial work per event. -/
theorem periodTowerBase_feas {Γ : Ctx} {ans : Γ.ι → AllowedAnswers SamplingAndCoins}
    {n : Γ.ι → ℕ} {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {q : ∀ i, WrittenShearQuery (n i)} (hn : PolyU Γ n) (hT : Poly Γ T) (hq : Poly Γ q)
    (hp : ∀ i, (periodBaseTraceGram (T i) (q i)).PosDef) :
    Feas Γ ans fun i => periodTowerBase (T i) (q i) := by
  let G i := periodBaseTraceGram (T i) (q i)
  have hG := periodBaseTraceGram_poly hn hT hq
  exact (periodGaussReduce_feas hG hp).bind
    (.pure (periodBaseReply_poly hn.weaken hq.snd.snd.weaken hG.weaken .var))

/-- The number of rational base events is linear in the bits of the trace
Gram and independent of the external sampling laws. -/
theorem periodTowerBase_events {n : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (q : WrittenShearQuery n) (hp : (periodBaseTraceGram T q).PosDef)
    (L : Laws SamplingAndCoins) :
    (periodTowerBase T q).events L ≤ 2 * bits (periodBaseTraceGram T q) + 3 := by
  let G := periodBaseTraceGram T q
  simp only [periodTowerBase, Alg.events, Alg.wp_bind, Alg.wp_pure]
  change (loop (gaussRound G) (![1,0],![0,1])).wp _ 1 0 ≤ _
  refine (wp_gaussRound fun _ => exchanges_le hp le_rfl).trans ?_
  push_cast
  rw [mul_one, add_assoc]
  gcongr
  norm_num

end PrimeFiltration.OneField
