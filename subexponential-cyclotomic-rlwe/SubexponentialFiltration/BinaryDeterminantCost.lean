import SubexponentialFiltration.DeterminantTable
import SubexponentialFiltration.BinaryProductsCost
import PrimeFiltration.SmoothTotientDeterminantCost

namespace SubexponentialFiltration

open QL QL.P01 QL.Shape PrimeFiltration OneField RankOne Matrix Module NumberField

theorem tableSchedulerDeterminantEntry_poly_binary {Γ : Ctx} {n k : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ} {one : ∀ i, Fin (n i) → ℚ}
    {x : ∀ i, WrittenLattice (n i) 2} {a : ∀ i, (Fin (n i) → ℚ) × ℚ}
    (hn : PolyU Γ n) (hk : PolyU Γ k) (hT : Poly Γ T) (hone : Poly Γ one)
    (hx : Poly Γ x) (ha : Poly Γ a) :
    Poly Γ fun i => tableSchedulerDeterminantEntry (T i) (one i) (x i) (k i) (a i) := by
  have H := writtenDeterminantUniform_poly hn (Poly.un_const 2) hT hx
  have h := (H.snd.app (QL.Poly.const (0 : Fin 1))).app (QL.Poly.const (0 : Fin 1))
  have b := tablePowerMajorizedTriple_poly hn hk hT hone h ha
  let er := (binaryFlags hk.toPoly hk.bd 2).enum
  let er' : PolyEnum Γ (fun i => Fin (writtenShapeRank (k i • ω 2 2))) :=
    PolyEnum.fin er.enumCard
  exact (Poly.fun_const er' (Poly.fun_const er' b.fst)).mk
    ((Poly.fun_const er' (Poly.fun_const er' b.snd.fst)).mk b.snd.snd)

theorem binaryDeterminant_feas {Γ : Ctx} {p n k : Γ.ι → ℕ} (cs : ℕ)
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
    (hp : PolyU Γ p) (hn : PolyU Γ n) (hx : Poly Γ x)
    (hT : Poly Γ T) (ho : Poly Γ one) (hk : PolyU Γ k) :
    Feas Γ (fun _ => baseAns cs) fun i => binaryDeterminant (p i) (T i) (one i) (x i) (k i) := by
  unfold binaryDeterminant
  refine (smoothDeterminantDescent_feas cs hz B hB short table one hOne v₀ enc (fun _ => by decide)
    hp hn (Poly.un_const 2) hx hT ho hk).bind ?_
  apply Feas.step []
  apply Poly.option_map Poly.var
  exact tableSchedulerDeterminantEntry_poly_binary hn.un_succ.weaken.weaken hk.weaken.weaken
    hT.weaken.weaken ho.weaken.weaken hx.weaken.weaken Poly.var

theorem binaryDetTable_feas {Γ : Ctx} {p n J attempts : Γ.ι → ℕ} (cs : ℕ)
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
    (hp : PolyU Γ p) (hn : PolyU Γ n) (hx : Poly Γ x)
    (hT : Poly Γ T) (ho : Poly Γ one) (hJ : PolyU Γ J) (ht : PolyU Γ attempts) :
    Feas Γ (fun _ => baseAns cs) fun i =>
      binaryDetTable (p i) (J i) (attempts i) (T i) (one i) (x i) := by
  let l (i : Γ.ι) := List.range (J i+1)
  let Δ := Γ.ext (fun _ => ℕ) fun i k => k ∈ l i
  have hl : Poly Γ l := Poly.list_range hJ.un_succ
  have hk : PolyU Δ (fun j => j.2.1) := PolyU.of_bd Poly.var
    (hJ.bd.weaken.of_le fun j => Nat.le_of_lt_succ (List.mem_range.mp j.2.2))
  have trial := binaryDeterminant_feas (Γ := Δ) cs
    (fun j => hz j.1) (fun j => B j.1) (fun j => hB j.1) (fun j => short j.1)
    (fun j => table j.1) (fun j => hOne j.1) (fun j => v₀ j.1) (fun j => enc j.1)
    hp.weaken hn.weaken hx.weaken hT.weaken ho.weaken hk
  unfold binaryDetTable
  refine Feas.mapTry hl ((Feas.tries ht.weaken trial).bind ?_)
  apply Feas.step []
  apply Poly.option_map Poly.var
  refine Poly.sigma_mk ?_ ?_
  · exact hk.toPoly.weaken.weaken
  · exact Poly.var

end SubexponentialFiltration
