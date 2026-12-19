import PrimeFiltration.PeriodSchedulerDeterminantTable
import PrimeFiltration.PeriodDeterminantPowerFeas
import PrimeFiltration.PeriodImprovementTrialCost
import QL.Run.Short.Subst

namespace PrimeFiltration.OneField

open QL QL.P01 QL.Shape Matrix Module NumberField RankOne

set_option maxHeartbeats 2300000 in
/-- The initialized determinant requests are polynomial in the number
of requested powers and the written lattice input. -/
theorem periodDeterminantCalls_feas {Γ : Ctx} {p n δ D : Γ.ι → ℕ} (cs power : ℕ)
    {K : Γ.ι → Type} [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    [∀ i, Fact (p i).Prime] [∀ i, IsCyclotomicExtension {p i} ℚ (K i)]
    {ζ : ∀ i, K i} {F : ∀ i, IntermediateField ℚ (K i)} [∀ i, IsTotallyReal (F i)]
    {θ : ∀ i, Basis (Fin (n i+1)) ℚ (F i)} {A : ∀ i, Fin (n i+1) → Finset (ZMod (p i))}
    {x : ∀ i, WrittenLattice (n i+1) (δ i)} {U : ∀ i, LatData (F i) (Fin (δ i))}
    (hz : ∀ i, IsPrimitiveRoot (ζ i) (p i)) (pres : ∀ i, IsPeriodPresentation (ζ i) (F i) (θ i) (A i))
    (size : ∀ i j, (A i j).card = finrank (F i) (K i))
    (realField : ∀ i (w : F i →+* ℂ), ∃ v : F i →+* ℝ, w = Complex.ofRealHom.comp v)
    (v₀ : ∀ i, Place (F i)) (enc : ∀ i, IsEncodingOf (θ i) (x i) (U i).lat)
    (δpos : ∀ i, 0 < δ i) (hp : PolyU Γ p) (hn : PolyU Γ n) (hδ : PolyU Γ δ)
    (hD : PolyU Γ D) (hx : Poly Γ x) (cells : Poly Γ fun i => writeCells (A i)) :
    let T i := periodMultiplicationTable (p i) (fun j => (A i j).image ZMod.val)
    let V i := Matrix.of (periodSharpRows (p i) (n i+1) (writeCells (A i)))
    Feas Γ (fun i => (baseAns cs).add (writtenPlaneAnswers (n i+1) power)) fun i =>
      ((periodDeterminantCalls (p i) (D i) (T i) (V i) (x i)).retry).inl := by
  intro T V
  let l i := List.range' 1 (D i)
  let Δ := Γ.ext (fun _ => ℕ) fun i k => k ∈ l i
  have hl : Poly Γ l := Poly.list_range' (Poly.const 1) hD
  have hk : PolyU Δ fun j => j.2.1 :=
    PolyU.of_bd Poly.var (hD.bd.weaken.of_le fun j => by
      have e := List.mem_range'.1 j.2.2
      omega)
  have attempts : PolyU Γ fun i => (D i+1).size+3 := (hD.toPoly.nat_add (Poly.const 1)).un_size.un_add (Poly.un_const 3)
  have trial := writtenDeterminantPowerDescent_feas (Γ := Δ) cs
    (fun j => hz j.1) (fun j => pres j.1) (fun j => size j.1) (fun j => realField j.1)
    (fun j => v₀ j.1) (fun j => enc j.1) (fun j => δpos j.1)
    hp.weaken hn.weaken hδ.weaken hx.weaken cells.weaken hk
  have calls : Feas Γ (fun _ => baseAns cs) fun i => periodDeterminantCalls (p i) (D i) (T i) (V i) (x i) :=
    Feas.mapTry hl (Feas.tries attempts.weaken trial)
  exact Feas.inl (ans := fun i => (baseAns cs).add (writtenPlaneAnswers (n i+1) power)) calls.retry

end PrimeFiltration.OneField
