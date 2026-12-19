import PrimeFiltration.SmoothTotientSchedulerDeterminantTable
import PrimeFiltration.SmoothTotientDeterminantCost
import PrimeFiltration.PeriodImprovementTrialCost
import QL.Run.Short.Subst

namespace PrimeFiltration

open QL QL.P01 QL.Shape Matrix Module NumberField OneField RankOne

set_option maxHeartbeats 2300000 in
/-- The initialized determinant requests are polynomial in the number
of requested powers and the written lattice input. -/
theorem smoothDeterminantCalls_feas {Γ : Ctx} {p n δ D : Γ.ι → ℕ} (cs power : ℕ)
    {K : Γ.ι → Type} [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    [∀ i, NeZero (p i)] [∀ i, IsCyclotomicExtension {p i} ℚ (K i)]
    {ζ : ∀ i, K i} {F : ∀ i, IntermediateField ℚ (K i)} [∀ i, IsTotallyReal (F i)]
    {θ : ∀ i, Basis (Fin (n i+1)) ℚ (F i)}
    {T : ∀ i, Fin (n i+1) → Fin (n i+1) → Fin (n i+1) → ℚ}
    {x : ∀ i, WrittenLattice (n i+1) (δ i)} {U : ∀ i, LatData (F i) (Fin (δ i))}
    (hz : ∀ i, IsPrimitiveRoot (ζ i) (p i))
    (B : ∀ i, Basis (Fin (n i+1)) ℤ (𝓞 (F i))) (hB : ∀ i j, (B i j : F i) = θ i j)
    (short : ∀ i (v : Place (F i)) j, |v (θ i j)| ≤ (p i : ℝ))
    (hTable : ∀ i, IsMultiplicationTable (θ i) (T i)) (one : ∀ i, Fin (n i+1) → ℚ)
    (hOne : ∀ i, (θ i).equivFun.symm (one i) = 1)
    (v₀ : ∀ i, Place (F i)) (enc : ∀ i, IsEncodingOf (θ i) (x i) (U i).lat)
    (δpos : ∀ i, 0 < δ i) (hp : PolyU Γ p) (hn : PolyU Γ n) (hδ : PolyU Γ δ)
    (hD : PolyU Γ D) (hx : Poly Γ x) (hT : Poly Γ T) (ho : Poly Γ one) :
    Feas Γ (fun i => (baseAns cs).add (writtenPlaneAnswers (n i+1) power)) fun i =>
      ((smoothDeterminantCalls (p i) (D i) (T i) (one i) (x i)).retry).inl := by
  let l i := List.range' 1 (D i)
  let Δ := Γ.ext (fun _ => ℕ) fun i k => k ∈ l i
  have hl : Poly Γ l := Poly.list_range' (Poly.const 1) hD
  have hk : PolyU Δ fun j => j.2.1 :=
    PolyU.of_bd Poly.var (hD.bd.weaken.of_le fun j => by
      have e := List.mem_range'.1 j.2.2
      omega)
  have attempts : PolyU Γ fun i => (D i+1).size+3 := (hD.toPoly.nat_add (Poly.const 1)).un_size.un_add (Poly.un_const 3)
  have trial := smoothDeterminantDescent_feas (Γ := Δ) cs
    (fun j => hz j.1) (fun j => B j.1) (fun j => hB j.1) (fun j => short j.1)
    (fun j => hTable j.1) (fun j => one j.1) (fun j => hOne j.1)
    (fun j => v₀ j.1) (fun j => enc j.1) (fun j => δpos j.1)
    hp.weaken hn.weaken hδ.weaken hx.weaken hT.weaken ho.weaken hk
  have calls : Feas Γ (fun _ => baseAns cs) fun i => smoothDeterminantCalls (p i) (D i) (T i) (one i) (x i) :=
    Feas.mapTry hl (Feas.tries attempts.weaken trial)
  exact Feas.inl (ans := fun i => (baseAns cs).add (writtenPlaneAnswers (n i+1) power)) calls.retry

end PrimeFiltration
