import SubexponentialFiltration.WeakPlaneStage
import PrimeFiltration.TablePlaneAccept

namespace SubexponentialFiltration

open QL QL.P01 PrimeFiltration OneField Matrix

set_option maxHeartbeats 2100000 in
theorem generalFormAccept_poly {Γ : Ctx} {n : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ} {x : ∀ i, WrittenLattice (n i) 2}
    {A X : Γ.ι → ℚ} {H : ∀ i, WrittenPlaneForm (n i)}
    (hn : PolyU Γ n) (hT : Poly Γ T) (hx : Poly Γ x) (hA : Poly Γ A) (hX : Poly Γ X) (hH : Poly Γ H) :
    Poly Γ fun i => generalFormAccept (T i) (x i) (A i) (X i) (H i) := by
  classical
  let two : PolyU Γ fun _ => 2 := Poly.un_const 2
  let en := PolyEnum.fin hn
  let ed := PolyEnum.fin (two.un_mul hn)
  let er := PolyEnum.fin two
  let Δ := Γ.all fun i => Fin (2*n i)
  let Ω := Δ.all fun i => Fin (2*n i.1)
  let Ξ := Ω.all fun _ => Fin 2
  have i : Poly Δ (fun i => i.2.1) := Poly.var
  have j : Poly Ω (fun i => i.2.1) := Poly.var
  have r : Poly Ξ (fun i => i.2.1) := Poly.var
  let basis := periodParentRows_poly hn two hx
  have left : Poly Ω (fun i => periodParentRows (x i.1.1) i.1.2.1) := (basis.weaken.app i).weaken
  have right : Poly Ω (fun i => periodParentRows (x i.1.1) i.2.1) := basis.weaken.weaken.app j
  have form : Poly Ξ (fun i => (H i.1.1.1).row i.2.1) := hH.rows.weaken.weaken.weaken.app r
  have mul : Poly Ω (fun i u => periodDotProduct (T i.1.1) (H i.1.1 u) (periodParentRows (x i.1.1) i.2.1)) :=
    Poly.lam er.weaken.weaken (periodDotProduct_poly hn.weaken.weaken.weaken two.weaken.weaken.weaken
      hT.weaken.weaken.weaken form right.weaken)
  have value := periodDotProduct_poly hn.weaken.weaken two.weaken.weaken hT.weaken.weaken left mul
  have integral : Poly Γ (fun i => ∀ a b k, (periodDotProduct (T i) (periodParentRows (x i) a)
      (fun u => periodDotProduct (T i) (H i u) (periodParentRows (x i) b)) k).den = 1) := by
    apply Poly.forall_enum ed
    apply Poly.forall_enum ed.weaken
    apply Poly.forall_enum en.weaken.weaken
    exact (value.weaken.app Poly.var).rat_den.eq (QL.Poly.const 1)
  let lo := periodRationalFormScale_poly hn two hx.snd (QL.Poly.const (1/3:ℚ))
  let hi := periodRationalFormScale_poly hn two hx.snd (hA.rat_mul hX)
  exact integral.and' ((periodTraceGram_poly hT (periodWrittenFormSub_poly hn two hH lo)).posSemidef.and'
    (periodTraceGram_poly hT (periodWrittenFormSub_poly hn two hi hH)).posSemidef)

theorem guardGeneralForm_feas {Γ : Ctx} {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)]
    {ans : ∀ i, AllowedAnswers (S i)} {n : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ} {x : ∀ i, WrittenLattice (n i) 2}
    {A X : Γ.ι → ℚ} {H : ∀ i, Option (WrittenPlaneForm (n i))}
    (hn : PolyU Γ n) (hT : Poly Γ T) (hx : Poly Γ x) (hA : Poly Γ A) (hX : Poly Γ X) (hH : Poly Γ H) :
    Feas Γ ans fun i => guardGeneralForm (T i) (x i) (A i) (X i) (H i) := by
  classical
  unfold guardGeneralForm
  apply Feas.step []
  exact hH.option_filter ((generalFormAccept_poly hn.weaken hT.weaken hx.weaken hA.weaken hX.weaken Poly.var).decide)

end SubexponentialFiltration
