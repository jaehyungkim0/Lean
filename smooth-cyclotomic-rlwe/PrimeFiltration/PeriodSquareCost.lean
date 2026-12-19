import PrimeFiltration.PeriodSquareLoopCost
import PrimeFiltration.PeriodQuadricFormsCost
import PrimeFiltration.PeriodTableauTerminalDataCost
import QL.P01.Counts.Elementary.Numbers

namespace PrimeFiltration.OneField

open QL QL.P01 QL.Shape QL.Square QL.Maps Matrix Module NumberField RankOne

variable {Γ : Ctx} {p n δ : Γ.ι → ℕ} {ν : ∀ i, Shape (δ i)}

private abbrev α (i : Γ.ι) := Path (ν i) (ν i)
private noncomputable abbrev r (i : Γ.ι) := Enumeration.card (SST (ν i))
private noncomputable abbrev s (i : Γ.ι) (a : α (ν := ν) i) := Enumeration.card (SST a.shape)

theorem writtenSquareTolerances_poly {scale : ∀ i, α (ν := ν) i → ℚ}
    (hp : Poly Γ p) (hn : Poly Γ n) (hδ : PolyU Γ δ) (hν : Poly Γ ν)
    (roomBound : PBd Γ fun i => room (δ i) (2*(ν i).cols)) (hs : Poly Γ scale) :
    Poly Γ fun i => writtenSquareTolerances (p i) (n i) (ν i) (scale i) := by
  have hShape := Maps.Family.path hν roomBound
  have hm := (Poly.const 4).nat_mul (((Poly.const 1).nat_add
    ((Poly.const 2).nat_mul hν.shape_cols)).nat_pow (hδ.un_pow 2))
  apply Poly.lam hShape.base.path
  exact writtenSquareTolerance_poly hp.weaken hn.weaken hm.weaken
    (Poly.epsRootSq hν.weaken Poly.var) (hs.weaken.app Poly.var)

theorem writtenSquareRounded_poly {χ : ∀ i, WrittenSquareFunctionals (n i) (s (ν := ν) i)}
    (hn : PolyU Γ n) (hν : Poly Γ ν)
    (roomBound : PBd Γ fun i => room (δ i) (2*(ν i).cols)) (hχ : Poly Γ χ) :
    Poly Γ fun i => writtenSquareRounded (Enumeration.equiv (SST (ν i)))
      (fun a => Enumeration.equiv (SST a.shape)) (χ i) := by
  have fam := Maps.Family.path hν roomBound
  exact writtenFilteredRoundedSum_poly hn fam.base.enum.enumCard (Poly.finset_univ fam.base.path)
    fam.shape.enum.enumCard (rationalSquareRoundingMaps_poly hν roomBound).snd.fst
    (hχ.weaken.app Poly.var)

private theorem writtenSquareTolerance_pos {p n m : ℕ} {e t : ℚ}
    (hp : 0 < p) (hn : 0 < n) (he : 0 < e) (ht : 0 < t) :
    0 < writtenSquareTolerance p n m e t := by
  let d : ℚ := periodRootLog (n*m) * (e*t)
  have L : (0 : ℚ) < periodRootLog (n*m) := by
    exact_mod_cast (Nat.succ_pos (20*(n*m)).log2)
  have dp : 0 < d := mul_pos L (mul_pos he ht)
  have dr : (0 : ℝ) < d := Rat.cast_pos.2 dp
  have root := rootAbove_spec (Real.sqrt_pos.2 dr) (a := 2) (p := 1)
    (by decide) (by decide) (Real.sq_sqrt dr.le)
  have rpos : 0 < rootAbove d 2 1 := Rat.cast_pos.1 ((Real.sqrt_pos.2 dr).trans root.1)
  change 0 < 8 * (p : ℚ) * n * 1 * rootAbove d 2 1
  positivity

set_option maxHeartbeats 2300000 in
theorem writtenSquare_feas (K : Γ.ι → Type) [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    [∀ i, Fact (p i).Prime] [∀ i, IsCyclotomicExtension {p i} ℚ (K i)]
    {ζ : ∀ i, K i} {F : ∀ i, IntermediateField ℚ (K i)}
    {θ : ∀ i, Basis (Fin (n i)) ℚ (F i)} {A : ∀ i, Fin (n i) → Finset (ZMod (p i))}
    (cs : ℕ) (hz : ∀ i, IsPrimitiveRoot (ζ i) (p i))
    (pres : ∀ i, IsPeriodPresentation (ζ i) (F i) (θ i) (A i))
    (size : ∀ i t, (A i t).card = finrank (F i) (K i))
    (U : ∀ i, LatData (F i) (Fin (δ i)))
    {x : ∀ i, WrittenLattice (n i) (δ i)}
    {G : ∀ i, WrittenSquareMajorants (n i) (s (ν := ν) i)}
    {scale : ∀ i, α (ν := ν) i → ℚ} (spos : ∀ i a, 0 < scale i a)
    (hp : Poly Γ p) (hn : PolyU Γ n) (hδ : PolyU Γ δ) (hν : Poly Γ ν)
    (roomBound : PBd Γ fun i => room (δ i) (2*(ν i).cols))
    (hCells : Poly Γ fun i => writeCells (A i)) (hx : Poly Γ x) (hG : Poly Γ G)
    (hScales : Poly Γ scale) :
    Feas Γ (fun _ => baseAns cs) fun i => writtenSquare (p i) (writeCells (A i)) (x i)
      (Enumeration.equiv (SST (ν i))) (fun a => Enumeration.equiv (SST a.shape)) (G i) (scale i) := by
  let fam := Maps.Family.path hν roomBound
  let e i := Enumeration.equiv (SST (ν i))
  let f (i : Γ.ι) (a : α (ν := ν) i) := Enumeration.equiv (SST a.shape)
  let ρ i := writtenSquareTolerances (p i) (n i) (ν i) (scale i)
  let X i := nearX (∑ a, ρ i a)
  let table i := periodMultiplicationTable (p i) (readPeriodCells (n i) (writeCells (A i)))
  let H i := writtenWeylMetric (table i) (x i).2 (ν i) (e i)
  let hρ : Poly Γ ρ := writtenSquareTolerances_poly hp hn.toPoly hδ hν roomBound hScales
  have sum : Poly Γ fun i => ∑ a, ρ i a := by
    apply Poly.finset_sum (Poly.const (1 : ℚ)) (Poly.finset_univ fam.base.path)
    exact hρ.weaken.app Poly.var
  have sumPos (i : Γ.ι) : 0 < ∑ a, ρ i a := by
    have dim : 0 < n i := by rw [← Fintype.card_fin (n i), ← finrank_eq_card_basis (θ i)]; exact finrank_pos
    exact Finset.sum_pos (fun a _ => writtenSquareTolerance_pos (Fact.out : (p i).Prime).pos dim
      (epsRootSq_pos a) (spos i a)) Finset.univ_nonempty
  have hX : Poly Γ X := sum.nearX sumPos
  have htable : Poly Γ table := periodMultiplicationTable_poly hp (readPeriodCells_poly hn hCells)
  have hH : Poly Γ H := writtenWeylMetric_poly hn hδ fam.base htable hx.snd
  have hr : PolyU Γ (r (ν := ν)) := fam.base.enum.enumCard
  have cap := periodRationalFormScale_poly hn hr hH (hX.rat_div (Poly.const 2))
  let run i := filteredRoundingLoop
    (writtenSquareTrial (p i) (writeCells (A i)) (x i) (e i) (f i) ((X i/2 : ℚ) • H i) (G i) (ρ i))
    (Finset.univ : Finset (α (ν := ν) i)).sort (fun _ _ _ => 0)
  let Δ := Γ.ext (fun i => WrittenSquareFunctionals (n i) (s (ν := ν) i)) fun i χ =>
    (run i).Out (baseAns cs) (some χ)
  have runTime : Feas Γ (fun _ => baseAns cs) run :=
    writtenSquareLoop_feas K (ν := ν) cs hz pres size U hp hn hδ hν roomBound hCells hx cap hG hρ
  unfold writtenSquare
  apply runTime.andThen
  apply Feas.step
  have b : Poly Δ fun q => 5/4 * X q.1 * (r (ν := ν) q.1 : ℚ) :=
    (((Poly.const (5/4 : ℚ)).rat_mul hX).rat_mul hr.toPoly.rat_natCast).weaken
  have rounded := writtenSquareRounded_poly (Γ := Δ) hn.weaken hν.weaken roomBound.weaken Poly.var
  have total := periodWrittenFormAdd_poly hn.weaken hr.weaken rounded
    (Poly.transpose (PolyEnum.fin hr).weaken rounded)
  exact (total.mk ((periodRationalFormScale_poly hn.weaken hr.weaken hH.weaken b).mk b)).some

end PrimeFiltration.OneField
