import PrimeFiltration.PeriodTowerChildReply
import PrimeFiltration.PeriodTowerResolveCost
import PrimeFiltration.PeriodDyadicSchedulerCyclesFeas
import QL.P01.Counts.Sizes.Stages

namespace PrimeFiltration.OneField

open QL QL.P01 QL.Approx QL.Boot QL.Shape QL.Square Matrix Module NumberField

theorem periodTowerFundamentalIndex_poly {Γ : Ctx} {δ D : Γ.ι → ℕ}
    {R : ∀ i, Kit (δ i)} [∀ i, (R i).Coded] [∀ i, (R i).Plain]
    {C : ∀ i, (R i).Tab (D i)}
    (hδ : PolyU Γ δ) (hD : PolyU Γ D) (space : Roomy Γ δ D)
    (hR : Kit.Fast Γ R) (hC : Poly Γ C) (one : ∀ i, 1 ≤ D i) :
    let h := fun i => (C i).get (ω (δ i) 1)
    Poly Γ h ∧ PolyEnum Γ (fun i => SST (ω (δ i) 1)) := by
  intro h
  have w := Poly.shape_ω hδ (Poly.const 1)
  have small : ∀ i, (ω (δ i) 1).cols ≤ 2 * D i := fun i => (cols_ω_le 1).trans (by have := one i; omega)
  have first : Poly Γ h := Kit.Tab.get.poly hR hD space hC w small
  have enum := (Flags.of_room w space small).sst.enum
  exact ⟨first, enum⟩

set_option maxHeartbeats 3800000 in
/-- The terminal continuation requires only the computed table, written
child, and relative frame. It introduces no oracle call. -/
theorem periodTowerChildEnding_poly {Γ : Ctx} {p n m d D : Γ.ι → ℕ}
    {K : Γ.ι → Type} [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    {F : ∀ i, IntermediateField ℚ (K i)} {α : ∀ i, Basis (Fin (n i)) ℚ (F i)}
    {U : ∀ i, HermitianLattice (F i) (Fin (2*d i))}
    {R : ∀ i, Kit (2*d i)} [∀ i, (R i).Coded] [∀ i, (R i).Plain]
    {C : ∀ i, (R i).Tab (D i)}
    (asWritten : ∀ i, (R i).Form (ω (2*d i) 1) = WrittenNormalizedMajorant (n i)
      (writtenShapeRank (ω (2*d i) 1)))
    (code : ∀ i z, enc (cast (asWritten i) z) = enc z)
    {low : ∀ i, Fin (n i) → Finset ℕ} {up : ∀ i, Fin (m i) → Finset ℕ}
    {x : Γ.ι → ℚ} {ids : ∀ i, Fin (d i) → Fin (m i)}
    {lattice : ∀ i, WrittenLattice (n i) (2*d i)}
    {J : ∀ i, Matrix (Fin (2*d i)) (Fin (2*d i)) (Fin (n i) → ℚ)}
    {W : ∀ i, List (WrittenSaturated (α i) (U i))}
    (hp : Poly Γ p) (hn : PolyU Γ n) (hm : PolyU Γ m) (hd : PolyU Γ d)
    (hlo : Poly Γ low) (hup : Poly Γ up) (hx : Poly Γ x) (hi : Poly Γ ids)
    (hLat : Poly Γ lattice) (hJ : Poly Γ J) (hW : Poly Γ W)
    (hD : PolyU Γ D) (space : Roomy Γ (fun i => 2*d i) D)
    (hR : Kit.Fast Γ R) (hC : Poly Γ C) (pos : ∀ i, 0 < 2*d i) (one : ∀ i, 1 ≤ D i) :
    Poly Γ fun i => periodTowerResolve (α := α i) (U := U i) (p i) (low i) (up i) (x i) (ids i)
      (lattice i) (J i) (periodTowerTerminalForm (pos i) (cast (asWritten i) ((C i).get (ω (2*d i) 1)))) (W i) := by
  let rank := (Poly.un_const 2).un_mul hd
  obtain ⟨first, enum⟩ := periodTowerFundamentalIndex_poly rank hD space hR hC one
  have first' : Poly Γ fun i => cast (asWritten i) ((C i).get (ω (2*d i) 1)) :=
    first.of_enc (fun i => (code i _).symm)
  have form := periodTowerTerminalForm_poly rank pos enum first'
  exact periodTowerResolve_poly hp hn hm hd hlo hup hx hi hLat hJ form hW

set_option maxRecDepth 2000 in
set_option maxHeartbeats 6800000 in
/-- Polynomial work per event for the mathematical child scheduler and
its continuation, with the same room and answer cap. -/
theorem periodTowerChildReply_feas
    {Γ : Ctx} {p n m d : Γ.ι → ℕ} (cs power : ℕ)
    {K : Γ.ι → Type} [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    [∀ i, Fact (Nat.Prime (p i))] [∀ i, IsCyclotomicExtension {p i} ℚ (K i)]
    {ζ : ∀ i, K i} {F : ∀ i, IntermediateField ℚ (K i)} [∀ i, IsTotallyReal (F i)]
    {α : ∀ i, Basis (Fin (n i+1)) ℚ (F i)} {A : ∀ i, Fin (n i+1) → Finset (ZMod (p i))}
    {U : ∀ i, LatData (F i) (Fin (2*d i))} {lattice : ∀ i, WrittenLattice (n i+1) (2*d i)}
    {scale x : Γ.ι → ℚ} {up : ∀ i, Fin (m i) → Finset ℕ} {ids : ∀ i, Fin (d i) → Fin (m i)}
    {J : ∀ i, Matrix (Fin (2*d i)) (Fin (2*d i)) (Fin (n i+1) → ℚ)}
    {laws : ∀ i, Laws (writtenPlaneSig (n i+1))} {failure : Γ.ι → ℝ}
    (hz : ∀ i, IsPrimitiveRoot (ζ i) (p i)) (pres : ∀ i, IsPeriodPresentation (ζ i) (F i) (α i) (A i))
    (size : ∀ i a, (A i a).card = finrank (F i) (K i))
    (realField : ∀ i (w : F i →+* ℂ), ∃ v : F i →+* ℝ, w = Complex.ofRealHom.comp v)
    (enc : ∀ i, IsEncodingOf (α i) (lattice i) (U i).lat) (v₀ : ∀ i, Place (F i))
    (ok : ∀ i, ParOk (periodCalibration (p i) (n i+1), 2*d i, 1))
    (space : Roomy Γ (fun i => 2*d i) fun i => (periodSchedulerSetting (ok i)).D)
    (hp : PolyU Γ p) (hn : PolyU Γ n) (hm : PolyU Γ m) (hd : PolyU Γ d)
    (hCells : Poly Γ fun i => writeCells (A i)) (hLat : Poly Γ lattice) (hScale : Poly Γ scale)
    (hup : Poly Γ up) (hx : Poly Γ x) (hi : Poly Γ ids) (hJ : Poly Γ J)
    (lo : ∀ i, 1 ≤ scale i)
    (hhigh : ∀ i, scale i ≤ periodSchedulerCallTheta (p i) (n i+1) (2*d i) 1)
    (plane : ∀ i t, ∀ μ ∈ laws i
      (writtenImprovementPlaneQuery (periodSchedulerCallTheta (p i) (n i+1) (2*d i) 1) t),
      μ.prob {a | ¬WrittenPlaneReply.Correct (α i) (periodSchedulerCallTheta (p i) (n i+1) (2*d i) 1)
        (periodSchedulerCallTheta_pow (ok i)) (scale i) t a} ≤ failure i)
    (accurate : ∀ i, failure i ≤ 1/32) :
    Feas Γ (fun i => (baseAns cs).add (writtenPlaneAnswers (n i+1) power)) fun i =>
      periodTowerChildReply (ok i) (U i) (lattice i) (enc i) (A i) (up i) (x i) (ids i) (J i) (scale i) := by
  let δ i := 2*d i
  let P i := periodSchedulerSetting (ok i)
  let N i := periodCalibration (p i) (n i+1)
  let Θ i := periodSchedulerTheta (p i) (n i+1) (δ i) 1
  let low (i : Γ.ι) := fun j => (A i j).image ZMod.val
  let T (i : Γ.ι) := periodMultiplicationTable (p i) (low i)
  let R (i : Γ.ι) := periodDyadicSchedulerKit (α i) (U i).lat (p i) (N i) (P i).M (Θ i) (T i) (lattice i)
  let S (i : Γ.ι) := (R i).Tab (P i).D × (List (R i).Sub × (R i).Tab (P i).D)
  let ans i := (baseAns cs).add (writtenPlaneAnswers (n i+1) power)
  let run i := periodDyadicSchedulerCycles (ok i) (U i) (lattice i) (enc i) (A i) (scale i)
  let Δ := Γ.ext S fun i y => (run i).Out (ans i) y
  have hδ := (Poly.un_const 2).un_mul hd
  have hn' := hn.un_add (Poly.un_const 1)
  have hlo : Poly Γ low := (readPeriodCells_poly hn' hCells).congr fun i => readPeriodCells_write (A i)
  have hT : Poly Γ T := periodMultiplicationTable_poly hp.toPoly hlo
  obtain ⟨_,hD,_,_⟩ := periodSchedulerSetting_poly hp hn' hδ (Poly.const 1) ok space
  have bound : Poly Γ fun i => periodInitialSlack (T i) (lattice i) :=
    periodInitialSlack_poly hn' hδ hT hLat
  have bnd := periodInitialSlack_bounded hn' hδ hT hLat
  have computation : Feas Γ ans run :=
    periodDyadicSchedulerCycles_feas cs power hz pres size realField enc v₀ ok space hp hn hδ (Poly.const 1)
      hCells hLat hScale lo hhigh plane accurate
  unfold periodTowerChildReply
  refine computation.bind (.step [] ?_)
  have out : Poly Δ fun i => i.2.1 := Poly.var
  obtain ⟨_,_,fast⟩ := periodDyadicModel_exists_fast (Γ := Δ) hn'.weaken hδ.weaken hp.weaken
    hLat.weaken (Poly.const 1) bound.weaken bnd.weaken hCells.weaken
    (fun i => hz i.1) (fun i => pres i.1) (fun i => size i.1) (fun i => realField i.1)
    (fun i => enc i.1) (fun i => v₀ i.1) (fun i => ok i.1) space.weaken
  have hR : Kit.Fast Δ (fun i => R i.1) := fast.kit
  exact periodTowerChildEnding_poly (R := fun i : Δ.ι => R i.1) (fun _ => rfl) (fun _ _ => rfl)
    hp.toPoly.weaken hn'.weaken hm.weaken hd.weaken hlo.weaken hup.weaken hx.weaken hi.weaken
    hLat.weaken hJ.weaken out.snd.fst hD.weaken space.weaken hR out.snd.snd
    (fun i => two_pos.trans_le (ok i.1).two_le) (fun i => (four_le_DOf (ok i.1)).trans' (by decide))

end PrimeFiltration.OneField
