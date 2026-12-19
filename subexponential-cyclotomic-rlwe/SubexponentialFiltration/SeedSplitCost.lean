import SubexponentialFiltration.ScalarRoundCost
import SubexponentialFiltration.SeedSplitSpec

namespace SubexponentialFiltration

open QL QL.P01 PrimeFiltration OneField RankOne Matrix Module NumberField

theorem matrixTwoEntries_poly {Γ : Ctx} {n : Γ.ι → ℕ} {a b c d : ∀ i, Fin (n i) → ℚ}
    (ha : Poly Γ a) (hb : Poly Γ b) (hc : Poly Γ c) (hd : Poly Γ d) :
    Poly Γ (fun i => (!![a i,b i;c i,d i] : Matrix (Fin 2) (Fin 2) (Fin (n i) → ℚ))) := by
  let en : PolyEnum Γ (fun _ => Fin 2) := PolyEnum.fin (Poly.un_const 2)
  let Δ := Γ.all (fun _ => Fin 2)
  let Ω := Δ.all (fun _ => Fin 2)
  have i : Poly Δ (fun i => i.2.1) := Poly.var
  have j : Poly Ω (fun i => i.2.1) := Poly.var
  apply Poly.matrix_of
  apply Poly.lam en
  apply Poly.lam (Γ := Δ) en.weaken
  refine (Poly.ite' (i.weaken.eq (QL.Poly.const 0))
    (Poly.ite' (j.eq (QL.Poly.const 0)) ha.weaken.weaken hb.weaken.weaken)
    (Poly.ite' (j.eq (QL.Poly.const 0)) hc.weaken.weaken hd.weaken.weaken)).congr ?_
  rintro ⟨⟨i,⟨a,_⟩⟩,⟨b,_⟩⟩
  fin_cases a <;> fin_cases b <;> rfl

theorem scalarProductInput_poly {Γ : Ctx} {n : Γ.ι → ℕ} {i j : Fin 2}
    {x : ∀ a, WrittenLattice (n a) 2} {g h : ∀ a, Fin (n a) → ℚ}
    (hn : PolyU Γ n) (hx : Poly Γ x) (hg : Poly Γ g) (hh : Poly Γ h) :
    Poly Γ fun a => scalarProductInput (x a) i j (g a) (h a) := by
  let en : PolyEnum Γ (fun _ => Fin 2) := PolyEnum.fin (Poly.un_const 2)
  have z : Poly Γ (fun a => (0 : Fin (n a) → ℚ)) :=
    Poly.fun_const (PolyEnum.fin hn) (QL.Poly.const (0:ℚ))
  let Δ := Γ.all fun _ => Fin 2
  have k : Poly Δ (fun a => a.2.1) := Poly.var
  exact (Poly.lam en (Poly.ite' (k.eq (QL.Poly.const 0))
    (hx.fst.app (QL.Poly.const i)).weaken (hx.fst.app (QL.Poly.const j)).weaken)).mk
    (matrixTwoEntries_poly hg z z hh)

theorem writtenSplitCross_poly {Γ : Ctx} {n : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {t h₀ h₁ a : ∀ i, Fin (n i) → ℚ}
    (hT : Poly Γ T) (ht : Poly Γ t) (h0 : Poly Γ h₀) (h1 : Poly Γ h₁) (ha : Poly Γ a) :
    Poly Γ fun i => writtenSplitCross (T i) (t i) (h₀ i) (h₁ i) (a i) :=
  h1.pi_add (periodProduct_poly hT ht (ha.pi_sub h0 (Poly.var.fst.rat_sub Poly.var.snd)))
    (Poly.var.fst.rat_add Poly.var.snd)

theorem writtenSplitLast_poly {Γ : Ctx} {n : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {t h₀ h₁ h₂ a b : ∀ i, Fin (n i) → ℚ}
    (hn : PolyU Γ n) (hT : Poly Γ T) (ht : Poly Γ t) (h0 : Poly Γ h₀) (h1 : Poly Γ h₁)
    (h2 : Poly Γ h₂) (ha : Poly Γ a) (hb : Poly Γ b) :
    Poly Γ fun i => writtenSplitLast (T i) (t i) (h₀ i) (h₁ i) (h₂ i) (a i) (b i) := by
  let v := periodProduct_poly hT ht (hb.pi_sub h1 (Poly.var.fst.rat_sub Poly.var.snd))
  have twice : Poly Γ fun i => (2:ℚ) • periodProduct (T i) (t i) (b i-h₁ i) :=
    Poly.lam (PolyEnum.fin hn) ((QL.Poly.const (2:ℚ)).rat_mul (v.weaken.app Poly.var))
  exact (h2.pi_add twice (Poly.var.fst.rat_add Poly.var.snd)).pi_sub
    (periodProduct_poly hT (periodProduct_poly hT ht ht) (ha.pi_sub h0 (Poly.var.fst.rat_sub Poly.var.snd)))
    (Poly.var.fst.rat_sub Poly.var.snd)

set_option maxHeartbeats 3200000 in
theorem seedSplitRound_feas {Γ : Ctx} {p n tries : Γ.ι → ℕ} (cs : ℕ)
    {K : Γ.ι → Type} [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    [∀ i, NeZero (p i)] [∀ i, IsCyclotomicExtension {p i} ℚ (K i)] {ζ : ∀ i, K i}
    {F : ∀ i, IntermediateField ℚ (K i)} [∀ i, IsTotallyReal (F i)]
    {θ : ∀ i, Basis (Fin (n i+1)) ℚ (F i)} {T : ∀ i, Fin (n i+1) → Fin (n i+1) → Fin (n i+1) → ℚ}
    {x : ∀ i, WrittenLattice (n i+1) 2} {U : ∀ i, LatData (F i) (Fin 2)}
    (hz : ∀ i, IsPrimitiveRoot (ζ i) (p i))
    (B : ∀ i, Basis (Fin (n i+1)) ℤ (𝓞 (F i))) (hB : ∀ i j, (B i j : F i) = θ i j)
    (short : ∀ i (v : Place (F i)) j, |v (θ i j)| ≤ (p i : ℝ))
    (table : ∀ i, IsMultiplicationTable (θ i) (T i)) {one : ∀ i, Fin (n i+1) → ℚ}
    (hOne : ∀ i, (θ i).equivFun.symm (one i) = 1)
    (v₀ : ∀ i, Place (F i)) (enc : ∀ i, IsEncodingOf (θ i) (x i) (U i).lat)
    {sigma : Γ.ι → ℚ}
    (hp : PolyU Γ p) (hn : PolyU Γ n) (hx : Poly Γ x)
    (hT : Poly Γ T) (ho : Poly Γ one) (ht : PolyU Γ tries) (hs : Poly Γ sigma) :
    Feas Γ (fun _ => baseAns cs) fun i =>
      seedSplitRound (p i) (tries i) (T i) (one i) (x i) (sigma i) := by
  let g (i : Γ.ι) := (x i).2 0 0
  let h (i : Γ.ι) := seedQuotientMetric (T i) (x i)
  let t (i : Γ.ι) := periodProduct (T i) ((x i).2 0 1) (tableScalarInverse (T i) (g i))
  let H (i : Γ.ι) := sigma i • (x i).2
  let e (i : Γ.ι) (j : Fin 2) := if j = 0 then g i else h i
  let two : PolyU Γ (fun _ => 2) := Poly.un_const 2
  let z := QL.Poly.const (Γ := Γ) (0:Fin 2)
  let o := QL.Poly.const (Γ := Γ) (1:Fin 2)
  let n' := hn.un_succ
  have gPoly : Poly Γ g := (hx.snd.app z).app z
  have cross := (hx.snd.app z).app o
  have tPoly : Poly Γ t := periodProduct_poly hT cross (tableScalarInverse_poly n' hT gPoly)
  have hPoly : Poly Γ h := ((hx.snd.app o).app o).pi_sub (periodProduct_poly hT cross tPoly) (Poly.var.fst.rat_sub Poly.var.snd)
  have HPoly : Poly Γ H := periodRationalFormScale_poly n' two hx.snd hs
  have positive (i : Γ.ι) (j : Fin 2) (v : Place (F i)) : 0 < v ((θ i).equivFun.symm (e i j)) := by
    obtain ⟨_,_,_,gp,hp⟩ := seedMetric_spec (table i) (x i) (U i) (enc i) (v₀ i)
    fin_cases j
    · exact gp v
    · exact hp v
  let input (i : Γ.ι) (a b : Fin 2) := scalarProductInput (x i) a b (e i a) (e i b)
  let localData (i : Γ.ι) (a b : Fin 2) := seedProductData (U i) a b _ _ (positive i a) (positive i b)
  have localEnc (i : Γ.ι) (a b : Fin 2) : IsEncodingOf (θ i) (input i a b) (localData i a b).lat :=
    (seedProductData_encoding (enc i) a b (e i a) (e i b) (positive i a) (positive i b)).1
  have first : Feas Γ (fun _ => baseAns cs) (fun i =>
      splitProductRound (p i) (tries i) (T i) (one i) (input i 0 0) (H i 0 0)) :=
    splitProductRound_feas cs hz B hB short table hOne v₀ (fun i => localEnc i 0 0)
      hp hn (scalarProductInput_poly n' hx gPoly gPoly) hT ho ht ((HPoly.app z).app z)
  let Δ := Γ.ext (fun i => Fin (n i+1) → ℚ) fun i a =>
    (splitProductRound (p i) (tries i) (T i) (one i) (input i 0 0) (H i 0 0)).Out (baseAns cs) (some a)
  have a : Poly Δ (fun i => i.2.1) := Poly.var
  let cb (i : Δ.ι) := writtenSplitCross (T i.1) (t i.1) (H i.1 0 0) (H i.1 0 1) i.2.1
  have second : Feas Δ (fun _ => baseAns cs) (fun i =>
      splitProductRound (p i.1) (tries i.1) (T i.1) (one i.1) (input i.1 0 1) (cb i)) :=
    splitProductRound_feas (Γ := Δ) cs (fun i => hz i.1) (fun i => B i.1) (fun i => hB i.1)
      (fun i => short i.1) (fun i => table i.1) (fun i => hOne i.1) (fun i => v₀ i.1)
      (fun i => localEnc i.1 0 1) hp.weaken hn.weaken
      (scalarProductInput_poly n' hx gPoly hPoly).weaken hT.weaken ho.weaken ht.weaken
      (writtenSplitCross_poly hT.weaken tPoly.weaken ((HPoly.app z).app z).weaken ((HPoly.app z).app o).weaken a)
  let Ω := Δ.ext (fun i => Fin (n i.1+1) → ℚ) fun i b =>
    (splitProductRound (p i.1) (tries i.1) (T i.1) (one i.1) (input i.1 0 1) (cb i)).Out (baseAns cs) (some b)
  have b : Poly Ω (fun i => i.2.1) := Poly.var
  let cc (i : Ω.ι) := writtenSplitLast (T i.1.1) (t i.1.1) (H i.1.1 0 0) (H i.1.1 0 1)
    (H i.1.1 1 1) i.1.2.1 i.2.1
  let run (i : Ω.ι) := splitProductRound (p i.1.1) (tries i.1.1) (T i.1.1) (one i.1.1) (input i.1.1 1 1) (cc i)
  have third : Feas Ω (fun _ => baseAns cs) run :=
    splitProductRound_feas (Γ := Ω) cs (fun i => hz i.1.1) (fun i => B i.1.1) (fun i => hB i.1.1)
      (fun i => short i.1.1) (fun i => table i.1.1) (fun i => hOne i.1.1) (fun i => v₀ i.1.1)
      (fun i => localEnc i.1.1 1 1) hp.weaken.weaken hn.weaken.weaken
      (scalarProductInput_poly n' hx hPoly hPoly).weaken.weaken hT.weaken.weaken ho.weaken.weaken ht.weaken.weaken
      (writtenSplitLast_poly n'.weaken.weaken hT.weaken.weaken tPoly.weaken.weaken
        ((HPoly.app z).app z).weaken.weaken ((HPoly.app z).app o).weaken.weaken ((HPoly.app o).app o).weaken.weaken
        a.weaken b)
  unfold seedSplitRound
  refine first.andThen (second.andThen (third.andThen (Feas.step [] ?_)))
  let Λ := Ω.ext (fun i => Fin (n i.1.1+1) → ℚ) fun i c => (run i).Out (baseAns cs) (some c)
  have c : Poly Λ (fun i => i.2.1) := Poly.var
  exact (matrixTwoEntries_poly a.weaken.weaken b.weaken b.weaken c).some

end SubexponentialFiltration
