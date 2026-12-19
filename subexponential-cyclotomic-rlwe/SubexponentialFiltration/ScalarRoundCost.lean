import SubexponentialFiltration.SplitProductRound
import PrimeFiltration.SmoothTotientDeterminantCost

namespace SubexponentialFiltration

open QL QL.P01 PrimeFiltration OneField RankOne Matrix Module NumberField

theorem writtenScalarRound_feas {Γ : Ctx} {m n : Γ.ι → ℕ} (cs : ℕ)
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {E : ∀ i, Fin (n i) → Fin 1 → Fin (n i) → ℚ}
    {phi major center g h : ∀ i, Fin (n i) → ℚ} {rho : Γ.ι → ℚ}
    (hm : Poly Γ m) (hn : PolyU Γ n) (hT : Poly Γ T) (hE : Poly Γ E)
    (ha : Poly Γ phi) (hb : Poly Γ major) (hc : Poly Γ center) (hg : Poly Γ g)
    (hh : Poly Γ h) (hρ : Poly Γ rho) :
    Feas Γ (fun _ => baseAns cs) fun i =>
      writtenScalarRound (m i) (T i) (E i) (phi i) (major i) (center i) (g i) (h i) (rho i) := by
  let one : PolyU Γ (fun _ => 1) := Poly.un_const 1
  let two : PolyU Γ (fun _ => 2) := Poly.un_const 2
  let eo := PolyEnum.fin one
  let et := PolyEnum.fin two
  let Δ := Γ.all fun _ => Fin 2
  let Ω := Δ.all fun _ => Fin 2
  have a : Poly Δ (fun i => i.2.1) := Poly.var
  have b : Poly Ω (fun i => i.2.1) := Poly.var
  have d : Poly Ω (fun i => i.1.2.1 = i.2.1) := a.weaken.eq b
  have L : Poly Γ (fun _ (i j : Fin 2) (_ : Fin 1) => (if i = j then 0 else 1 : ℚ)) :=
    Poly.lam et (Poly.lam et.weaken (Poly.fun_const eo.weaken.weaken
      (Poly.ite' d (QL.Poly.const 0) (QL.Poly.const 1))))
  have zero : Poly Γ (fun i => (0 : Fin (n i) → ℚ)) :=
    Poly.fun_const (PolyEnum.fin hn) (QL.Poly.const (0:ℚ))
  have entry : Poly Ω (fun i => (!![g i.1.1,0;0,h i.1.1] : Matrix (Fin 2) (Fin 2) (Fin (n i.1.1) → ℚ)) i.1.2.1 i.2.1) := by
    have cond := Poly.ite' d (Poly.ite' (b.eq (QL.Poly.const (0:Fin 2)))
      hg.weaken.weaken hh.weaken.weaken) zero.weaken.weaken
    exact cond.congr fun i => by
      rcases i with ⟨⟨i,⟨a,_⟩⟩,⟨b,_⟩⟩
      fin_cases a <;> fin_cases b <;> rfl
  have mat : Poly Γ (fun i => (!![g i,0;0,h i] : Matrix (Fin 2) (Fin 2) (Fin (n i) → ℚ))) := by
    have row : Poly Δ (fun i => (!![g i.1,0;0,h i.1] : Matrix (Fin 2) (Fin 2) (Fin (n i.1) → ℚ)).row i.2.1) :=
      Poly.lam (Γ := Δ) et.weaken entry
    exact Poly.matrix_of (Poly.lam et row)
  have cap := periodRationalFormScale_poly hn two mat hρ
  let run (i : Γ.ι) :=
    smoothLatticeRoundingAlg (m i) (T i) (E i) (fun _ _ : Fin 1 => phi i) (fun _ _ : Fin 1 => major i)
      (fun _ => center i) (fun a b (_ : Fin 1) => if a = b then 0 else 1)
      (rho i • (!![g i,0;0,h i] : Matrix (Fin 2) (Fin 2) (Fin (n i) → ℚ)))
  have step : Feas Γ (fun _ => baseAns cs) run :=
    smoothLatticeRoundingAlg_feas cs hn one hn two hm hT hE
      (Poly.fun_const eo (Poly.fun_const eo ha)) (Poly.fun_const eo (Poly.fun_const eo hb))
      (Poly.fun_const eo hc) L cap
  unfold writtenScalarRound
  refine step.bind (Feas.step [] ?_)
  let A (i : Γ.ι) := Fin 1 → Fin (n i) → ℚ
  let Δ := Γ.ext (fun i => Option (A i)) fun i => (run i).Out (baseAns cs)
  have o : Poly Δ (fun i => i.2.1) := Poly.var
  let Ω := Δ.ext (fun i => A i.1) fun i y => i.2.1 = some y
  have y : Poly Ω (fun i => i.2.1) := Poly.var
  exact o.option_map (f := fun _ x => x (0:Fin 1)) (y.app (QL.Poly.const 0))

set_option maxHeartbeats 2100000 in
theorem splitProductRound_feas {Γ : Ctx} {p n tries : Γ.ι → ℕ} (cs : ℕ)
    {K : Γ.ι → Type} [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    [∀ i, NeZero (p i)] [∀ i, IsCyclotomicExtension {p i} ℚ (K i)] {ζ : ∀ i, K i}
    {F : ∀ i, IntermediateField ℚ (K i)} [∀ i, IsTotallyReal (F i)]
    {θ : ∀ i, Basis (Fin (n i+1)) ℚ (F i)} {T : ∀ i, Fin (n i+1) → Fin (n i+1) → Fin (n i+1) → ℚ}
    {y : ∀ i, WrittenLattice (n i+1) 2} {U : ∀ i, LatData (F i) (Fin 2)}
    (hz : ∀ i, IsPrimitiveRoot (ζ i) (p i))
    (B : ∀ i, Basis (Fin (n i+1)) ℤ (𝓞 (F i))) (hB : ∀ i j, (B i j : F i) = θ i j)
    (short : ∀ i (v : Place (F i)) j, |v (θ i j)| ≤ (p i : ℝ))
    (table : ∀ i, IsMultiplicationTable (θ i) (T i)) {one : ∀ i, Fin (n i+1) → ℚ}
    (hOne : ∀ i, (θ i).equivFun.symm (one i) = 1)
    (v₀ : ∀ i, Place (F i)) (enc : ∀ i, IsEncodingOf (θ i) (y i) (U i).lat)
    {center : ∀ i, Fin (n i+1) → ℚ}
    (hp : PolyU Γ p) (hn : PolyU Γ n) (hy : Poly Γ y)
    (hT : Poly Γ T) (ho : Poly Γ one) (ht : PolyU Γ tries) (hc : Poly Γ center) :
    Feas Γ (fun _ => baseAns cs) fun i =>
      splitProductRound (p i) (tries i) (T i) (one i) (y i) (center i) := by
  let n' := hn.un_succ
  let two : PolyU Γ (fun _ => 2) := Poly.un_const 2
  let first := QL.Poly.const (Γ := Γ) (0:Fin 1)
  let raw := writtenDeterminantUniform_poly n' two hT hy
  let W := raw.fst.app first
  let H := (raw.snd.app first).app first
  let C (i : Γ.ι) : Matrix (Fin (n i+1)) (Fin (n i+1)) ℚ :=
    Matrix.of fun j k => ((writtenDeterminantUniform (T i) (y i)).1 0).2 j k /
      ((writtenDeterminantUniform (T i) (y i)).1 0).1
  have mat : Poly Γ C := by
    let Δ := Γ.all fun i => Fin (n i+1)
    let Ω := Δ.all fun i => Fin (n i.1+1)
    have a : Poly Δ (fun i => i.2.1) := Poly.var
    have b : Poly Ω (fun i => i.2.1) := Poly.var
    apply Poly.matrix_of
    apply Poly.lam (PolyEnum.fin n')
    apply Poly.lam (Γ := Δ) (PolyEnum.fin n'.weaken)
    exact ((W.snd.weaken.app a).weaken.app b).rat_intCast.rat_div W.fst.weaken.weaken.rat_natCast
  let basis := periodSharpLineBasis_poly (C := C) n' hT mat (primePowerSharpRows_poly n' hT)
  have E : Poly Γ (fun i j (_ : Fin 1) => periodSharpLineBasis (T i) (C i) (primePowerSharpRows (T i)) j) := by
    let Δ := Γ.all fun i => Fin (n i+1)
    have a : Poly Δ (fun i => i.2.1) := Poly.var
    exact Poly.lam (PolyEnum.fin n') (Poly.fun_const (PolyEnum.fin (Poly.un_const 1)) (basis.weaken.app a))
  unfold splitProductRound
  refine (Feas.tries ht (smoothDeterminantDescent_feas cs hz B hB short table one hOne v₀ enc
    (fun _ => by decide) hp hn two hy hT ho (Poly.un_const 1))).andThen ?_
  let Δ := Γ.ext (fun i => (Fin (n i+1) → ℚ) × ℚ) fun i a =>
    (Alg.tries (tries i) (smoothDeterminantDescent (p i) (T i) (one i) (y i) 1)).Out
      (baseAns cs) (some a)
  have a : Poly Δ (fun i => i.2.1) := Poly.var
  have f := tablePowerMajorizedTriple_poly n'.weaken (Poly.un_const 1)
    hT.weaken ho.weaken H.weaken a
  let tol := periodRootTolerance_poly (n'.toPoly.nat_mul hp.toPoly).weaken n'.toPoly.weaken f.snd.snd
  exact Feas.tries ht.weaken (writtenScalarRound_feas cs hp.toPoly.weaken n'.weaken hT.weaken E.weaken
    f.fst f.snd.fst hc.weaken ((hy.snd.app (QL.Poly.const 0)).app (QL.Poly.const 0)).weaken
    ((hy.snd.app (QL.Poly.const 1)).app (QL.Poly.const 1)).weaken tol)

end SubexponentialFiltration
