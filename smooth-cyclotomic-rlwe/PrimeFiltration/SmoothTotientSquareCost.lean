import PrimeFiltration.SmoothTotientSquare
import PrimeFiltration.TableRoundingGrid
import PrimeFiltration.PeriodSquareGridCost
import PrimeFiltration.PeriodSquareCost

namespace PrimeFiltration

open QL QL.P01 QL.Square QL.Shape QL.Maps Matrix Module NumberField OneField RankOne

section
variable {n δ r : ℕ} {ν : Shape δ} {s : Path ν ν → ℕ}

/-- The decoder denominator and a center-independent error envelope for
one intrinsic shape, computed from the same data as its query. -/
noncomputable def smoothSquareGrid (T : Fin n → Fin n → Fin n → ℚ) (one : Fin n → ℚ)
    (x : WrittenLattice n δ) (e : Fin r ≃ SST ν)
    (f : (a : Path ν ν) → Fin (s a) ≃ SST a.shape)
    (ρ : Path ν ν → ℚ) (a : Path ν ν) : ℕ × ℚ :=
  let D := primePowerSharpRows T
  let E := writtenSharpLatticeBasis (writtenSharpLatticeRows T D (tableWrittenWeylLattice T one x a.shape (f a)))
  let H := tableWrittenWeylMetric T one x.2 ν e
  let L := rationalSquareRoundingLift a e (f a)
  ((tableLatticeAnswerMatrix T E).den,
    tableRoundingErrorEnvelope T one L (writtenRoundingCap (ρ a) H))

theorem smoothSquareGrid_pos (T : Fin n → Fin n → Fin n → ℚ) (one : Fin n → ℚ)
    (x : WrittenLattice n δ) (e : Fin r ≃ SST ν)
    (f : (a : Path ν ν) → Fin (s a) ≃ SST a.shape)
    (ρ : Path ν ν → ℚ) (a : Path ν ν) :
    0 < (smoothSquareGrid T one x e f ρ a).1 :=
  Matrix.den_pos _

variable {p : ℕ} {F : Type} [Field F] [NumberField F]
    {θ : Basis (Fin n) ℚ F} {T : Fin n → Fin n → Fin n → ℚ}

set_option maxHeartbeats 1600000 in
theorem smoothSquareTrial_grid (hT : IsMultiplicationTable θ T)
    (one : Fin n → ℚ) (hOne : θ.equivFun.symm one = 1)
    (x : WrittenLattice n δ) (U : LatData F (Fin δ))
    (e : Fin r ≃ SST ν)
    (f : (a : Path ν ν) → Fin (s a) ≃ SST a.shape)
    (X : Matrix (Fin r) (Fin r) (Fin n → ℚ))
    (G : WrittenSquareMajorants n s) (ρ : Path ν ν → ℚ)
    (a : Path ν ν) (χ : WrittenSquareFunctionals n s) (answers : AllowedAnswers SamplingAndCoins) :
    let trial := smoothSquareTrial p T one x e f X G ρ a χ
    let bound := smoothSquareGrid T one x e f ρ a
    let c := writtenFilteredCenter Finset.univ X (fun b => rationalSquareRoundingTheta b e (f b))
      (fun b => rationalSquareRoundingComp b e (f b)) χ a
    trial.Sure answers fun o => ∀ y ∈ o, ∀ k t, (y k t).den ∣ bound.1 ∧ |y k t-c k t| ≤ bound.2 := by
  let C := rootFiltered (ν := ν) U (varpi Path.R F)
  let V := valid_rootFiltered U (isProj_varpi (decompHyp_path ν ν).hom U)
  let D := primePowerSharpRows T
  let E := writtenSharpLatticeBasis (writtenSharpLatticeRows T D (tableWrittenWeylLattice T one x a.shape (f a)))
  let H := tableWrittenWeylMetric T one x.2 ν e
  let cap := writtenRoundingCap (ρ a) H
  let L := rationalSquareRoundingLift a e (f a)
  let c := writtenFilteredCenter Finset.univ X (fun b => rationalSquareRoundingTheta b e (f b))
    (fun b => rationalSquareRoundingComp b e (f b)) χ a
  let q := roundingBlockCoordinates e
  let M := fromBlocks (U.weylN ν).T 0 0 (U.weylN ν).T
  have rd := V.roundingData (U.weyl ν).over a (m := (mRoot δ ν.cols : ℝ))
    (by exact_mod_cast one_le_mRoot δ ν.cols)
    (fun v => by exact_mod_cast card_Z_rootFiltered U (isProj_varpi (decompHyp_path ν ν).hom U) a v)
  have liftInj := (reindexNLat_roundingData (C.L a) (C.hatLift a) M (f a) q rd).inj
  have hinj : Function.Injective (roundingLiftMatrix L).mulVec :=
    roundingLiftMatrix_injective L _ (rationalSquareRoundingLift_eq a e (f a) U) liftInj
  dsimp only [smoothSquareTrial, smoothSquareGrid]
  intro opt out y get k t
  have grid := smoothLatticeRoundingAlg_grid p T E (G a).1 (G a).2 c L cap answers opt out y get
  exact ⟨grid.1 k t, tableRoundingErrorEnvelope_bound hT one hOne L hinj cap c y grid.2 k t⟩

end

section
set_option maxHeartbeats 1500000 in
/-- Compute the fixed grid for each intrinsic shape. Its parameters may
be large in value but have polynomial encoded size. -/
theorem smoothSquareGrid_poly {Γ : Ctx} {n δ : Γ.ι → ℕ} {ν : ∀ i, Shape (δ i)}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ} {one : ∀ i, Fin (n i) → ℚ}
    {x : ∀ i, WrittenLattice (n i) (δ i)} {ρ : ∀ i, Path (ν i) (ν i) → ℚ}
    (hn : PolyU Γ n) (hδ : PolyU Γ δ) (hν : Poly Γ ν)
    (roomBound : PBd Γ fun i => room (δ i) (2*(ν i).cols))
    (hT : Poly Γ T) (ho : Poly Γ one) (hx : Poly Γ x) (hρ : Poly Γ ρ) :
    let Δ := Γ.all fun i => Path (ν i) (ν i)
    Poly Δ fun q => smoothSquareGrid (T q.1) (one q.1) (x q.1)
      (Enumeration.equiv (SST (ν q.1)))
      (fun b => Enumeration.equiv (SST b.shape)) (ρ q.1) q.2.1 := by
  let Δ := Γ.all fun i => Path (ν i) (ν i)
  let family := Maps.Family.path hν roomBound
  let child := family.shape
  let base := family.base
  have width : PolyU Δ fun q => Enumeration.card (SST (ν q.1)) :=
    base.enum.enumCard.weaken
  have childRank := child.enum.enumCard
  have localN : PolyU Δ fun q => n q.1 := hn.weaken
  have D := primePowerSharpRows_poly hn hT
  have written := tableWrittenWeylLattice_poly localN hδ.weaken child hT.weaken ho.weaken hx.weaken
  have E := writtenSharpLatticeBasis_poly localN childRank
    (writtenSharpLatticeRows_poly localN childRank hT.weaken D.weaken written)
  have cap := writtenRoundingCap_poly localN width (tableWrittenWeylMetric_poly hn hδ base hT ho hx.snd).weaken
    (hρ.weaken.app Poly.var)
  have L := (rationalSquareRoundingMaps_poly hν roomBound).fst
  exact (tableLatticeAnswerMatrix_poly localN childRank (childRank.un_mul localN) hT.weaken E).matrix_den.mk
    (tableRoundingErrorEnvelope_poly localN childRank (width.un_add width) hT.weaken ho.weaken L cap)

end

section
variable {Γ : Ctx} {p n δ : Γ.ι → ℕ} {ν : ∀ i, Shape (δ i)}

private abbrev PathAt (i : Γ.ι) := Path (ν i) (ν i)
private noncomputable abbrev wide (i : Γ.ι) := Enumeration.card (SST (ν i))
private noncomputable abbrev fibre (i : Γ.ι) (a : PathAt (ν := ν) i) := Enumeration.card (SST a.shape)

set_option maxHeartbeats 1900000 in
theorem smoothSquareTrial_feas (cs : ℕ)
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ} {one : ∀ i, Fin (n i) → ℚ} {x : ∀ i, WrittenLattice (n i) (δ i)}
    {X : ∀ i, WrittenCovariance (n := n i) (r := wide (ν := ν) i)}
    {G : ∀ i, WrittenSquareMajorants (n i) (fibre (ν := ν) i)}
    {ρ : ∀ i, PathAt (ν := ν) i → ℚ}
    {a : ∀ i, PathAt (ν := ν) i} {χ : ∀ i, WrittenSquareFunctionals (n i) (fibre (ν := ν) i)}
    (hp : Poly Γ p) (hn : PolyU Γ n) (hδ : PolyU Γ δ) (hν : Poly Γ ν)
    (roomBound : PBd Γ fun i => room (δ i) (2*(ν i).cols))
    (hT : Poly Γ T) (ho : Poly Γ one) (hx : Poly Γ x) (hX : Poly Γ X)
    (hG : Poly Γ G) (hρ : Poly Γ ρ) (ha : Poly Γ a) (hχ : Poly Γ χ) :
    Feas Γ (fun _ => baseAns cs) fun i => smoothSquareTrial (p i) (T i) (one i) (x i)
      (Enumeration.equiv (SST (ν i))) (fun b => Enumeration.equiv (SST b.shape)) (X i) (G i) (ρ i) (a i) (χ i) := by
  let α := PathAt (ν := ν)
  let Δ := Γ.all α
  let s := fibre (ν := ν)
  let family := Maps.Family.path hν roomBound
  let base := family.base
  let child := family.shape
  let atShape := Flags.of_room (Poly.path_shape hν ha) roomBound fun i => cols_shape_le (a i)
  have hr : PolyU Γ (wide (ν := ν)) := base.enum.enumCard
  have hua : PolyU Γ fun i => s i (a i) := atShape.enum.enumCard
  have hu : PolyU Δ fun q => s q.1 q.2.1 := child.enum.enumCard
  have hD := primePowerSharpRows_poly hn hT
  let U := tableWrittenWeylLattice_poly hn hδ atShape hT ho hx
  have hE := writtenSharpLatticeBasis_poly hn hua (writtenSharpLatticeRows_poly hn hua hT hD U)
  have H := tableWrittenWeylMetric_poly hn hδ base hT ho hx.snd
  have cap := writtenRoundingCap_poly hn hr H (hρ.app ha)
  have data := rationalSquareRoundingMaps_poly hν roomBound
  have order : Poly Δ fun q => q.2.1 < a q.1 :=
    ((Poly.path_le hν.weaken ha.weaken Poly.var).not).congr_iff fun _ => not_le
  let e i := Enumeration.equiv (SST (ν i))
  let f (i : Γ.ι) (b : α i) := Enumeration.equiv (SST b.shape)
  let theta (i : Γ.ι) (b : α i) := rationalSquareRoundingTheta b (e i) (f i b)
  let comp (i : Γ.ι) (b : α i) := rationalSquareRoundingComp b (e i) (f i b)
  have hθ : Poly Δ fun q => theta q.1 q.2.1 := data.snd.fst
  have hcomp : Poly Δ fun q => comp q.1 q.2.1 := data.snd.snd
  have hχ' : Poly Δ fun q => χ q.1 q.2.1 := hχ.weaken.app Poly.var
  have index : PolyEnum Γ α := base.path
  have allComp : Poly Γ comp := Poly.lam index hcomp
  have selected : Poly Γ fun i => comp i (a i) := allComp.app ha
  have center : Poly Γ fun i => writtenFilteredCenter Finset.univ (X i) (theta i) (comp i) (χ i) (a i) := by
    apply writtenFilteredCenter_poly (Γ := Γ) (α := α) (n := n) (r := wide (ν := ν)) (s := s)
      (B := fun _ => Finset.univ) (X := X) (L := theta) (P := comp) (χ := χ) (a := a)
      hn hr (Poly.finset_univ index) hX hu hua hθ hχ' selected order
  have GG := hG.app ha
  have lift : Poly Δ fun q => rationalSquareRoundingLift q.2.1 (e q.1) (f q.1 q.2.1) := data.fst
  have lifts := Poly.lam (f := fun i a => rationalSquareRoundingLift a (e i) (f i a)) index lift
  exact smoothLatticeRoundingAlg_feas cs hn hua (hua.un_mul hn) (hr.un_add hr)
    hp hT hE GG.fst GG.snd center (lifts.app ha) cap

end

variable {Γ : Ctx} {p n δ : Γ.ι → ℕ} {ν : ∀ i, Shape (δ i)}

private abbrev shapeIndex (i : Γ.ι) := Path (ν i) (ν i)
private noncomputable abbrev shapeRank (i : Γ.ι) (a : shapeIndex (ν := ν) i) :=
  Enumeration.card (SST a.shape)
private noncomputable abbrev fullRank (i : Γ.ι) := Enumeration.card (SST (ν i))

set_option maxHeartbeats 600000 in
/-- The written square-root path loop is polynomial in the
given written data and tableau enumeration room. The fixed grids bound
every reachable rounding state. -/
theorem smoothSquareLoop_feas (cs : ℕ)
    {F : Γ.ι → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)]
    {θ : ∀ i, Basis (Fin (n i)) ℚ (F i)} {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ} {one : ∀ i, Fin (n i) → ℚ}
    (table : ∀ i, IsMultiplicationTable (θ i) (T i))
    (oneCorrect : ∀ i, (θ i).equivFun.symm (one i) = 1)
    (U : ∀ i, LatData (F i) (Fin (δ i)))
    {x : ∀ i, WrittenLattice (n i) (δ i)}
    {X : ∀ i, Matrix (Fin (fullRank (ν := ν) i))
      (Fin (fullRank (ν := ν) i)) (Fin (n i) → ℚ)}
    {G : ∀ i, WrittenSquareMajorants (n i) (shapeRank (ν := ν) i)}
    {ρ : ∀ i, shapeIndex (ν := ν) i → ℚ}
    (hp : Poly Γ p) (hn : PolyU Γ n) (hδ : PolyU Γ δ) (hν : Poly Γ ν)
    (roomBound : PBd Γ fun i => room (δ i) (2*(ν i).cols))
    (hT : Poly Γ T) (ho : Poly Γ one) (hx : Poly Γ x) (hX : Poly Γ X)
    (hG : Poly Γ G) (hρ : Poly Γ ρ) :
    Feas Γ (fun _ => baseAns cs) fun i => filteredRoundingLoop
      (smoothSquareTrial (p i) (T i) (one i) (x i) (Enumeration.equiv (SST (ν i)))
        (fun a => Enumeration.equiv (SST a.shape)) (X i) (G i) (ρ i))
      (Finset.univ : Finset (Path (ν i) (ν i))).sort (fun _ _ _ => 0) := by
  let α := shapeIndex (ν := ν)
  let s := shapeRank (ν := ν)
  let r := fullRank (ν := ν)
  let Δ := Γ.all α
  let V i := WrittenSquareFunctionals (n i) (s i)
  let e i := Enumeration.equiv (SST (ν i))
  let f (i : Γ.ι) (a : α i) := Enumeration.equiv (SST a.shape)
  let trial i := smoothSquareTrial (p i) (T i) (one i) (x i)
    (e i) (f i) (X i) (G i) (ρ i)
  let B (i : Γ.ι) : Finset (α i) := Finset.univ
  let grid (i : Γ.ι) (a : α i) := smoothSquareGrid (T i) (one i) (x i) (e i) (f i) (ρ i) a
  let L i a := rationalSquareRoundingTheta a (e i) (f i a)
  let P i a := rationalSquareRoundingComp a (e i) (f i a)
  let H i := filteredRoundingEnvelope (B i) (X i) (L i) (P i) (fun a => (grid i a).2)
  let den i a := (grid i a).1
  let lst i := (B i).sort
  let Good (i : Γ.ι) (pre : List (α i)) (χ : V i) := FilteredRoundingGrid (H i) (den i) pre.length χ
  let family := Maps.Family.path hν roomBound
  have ha : PolyEnum Γ α := family.base.path
  have hr : PolyU Γ r := family.base.enum.enumCard
  have hB : Poly Γ B := Poly.finset_univ ha
  let child := family.shape
  have hs : PolyU Δ fun q => s q.1 q.2.1 := child.enum.enumCard
  have maps := rationalSquareRoundingMaps_poly hν roomBound
  have hgrid := smoothSquareGrid_poly (x := x)
    (ρ := ρ) hn hδ hν roomBound hT ho hx hρ
  have hL : Poly Γ L := Poly.lam (f := L) ha maps.snd.fst
  have hP : Poly Γ P := Poly.lam (f := P) ha maps.snd.snd
  have hErr := Poly.lam (f := fun i a => (grid i a).2) ha hgrid.snd
  have hH : Poly Γ H := filteredRoundingEnvelope_poly ha hr hs hB hX hL hP hErr
  have order : Poly (Γ.all fun i => α i × α i) fun q => q.2.1.1 ≤ q.2.1.2 :=
    Poly.path_le hν.weaken Poly.var.fst Poly.var.snd
  have hList : Poly Γ lst := hB.finset_sort order
  have cap : Poly Γ fun i => (4*(H i)^6)^((lst i).length) :=
    ((Poly.const (4 : ℚ)).rat_mul (hH.rat_pow (Poly.un_const 6))).rat_pow hList.un_length
  have hDen : Poly Δ fun q => den q.1 q.2.1 := hgrid.fst
  have hDenPos (i : Γ.ι) (a : α i) : 0 < den i a :=
    smoothSquareGrid_pos (T i) (one i) (x i) (e i) (f i) (ρ i) a
  have bound := filteredRoundingState_small (Γ := Γ) (α := α) (n := n) (s := s)
    (d := den) (M := fun i => (4*(H i)^6)^((lst i).length)) ha hn hs hDen cap hDenPos
  have small : Small Γ V fun i χ => ∃ pre post, lst i = pre ++ post ∧ Good i pre χ :=
    bound.mono (fun i χ ⟨pre,post,split,good⟩ => by
      have less : pre.length ≤ (lst i).length := by rw [split, List.length_append]; omega
      exact filteredRoundingGrid_mono (filteredRoundingEnvelope_spec (B i) (X i) (L i) (P i)
        (fun a => (grid i a).2)).1 less good)
  have init : Poly Γ fun i => (fun (_ : α i) _ _ => (0 : ℚ) : V i) :=
    Poly.lam ha (Poly.lam (PolyEnum.fin hs)
      (Poly.lam (PolyEnum.fin hn).weaken.weaken (Poly.const 0)))
  change Feas Γ (fun _ => baseAns cs) fun i => filteredRoundingLoop (trial i) (lst i) (fun _ _ _ => 0)
  refine filteredRoundingLoop_feas_of_small cs hList init Good (fun i => filteredRoundingGrid_zero _ _) ?_
    small ?_
  · intro i pre a post χ _split prev opt out y get
    have cert := smoothSquareTrial_grid (p := p i) (table i) (one i) (oneCorrect i)
      (x i) (U i) (e i) (f i) (X i) (G i) (ρ i) a χ (baseAns cs) opt out y get
    obtain ⟨hH₀,hr₀,hB₀,hs₀,hX₀,hL₀,hP₀,hErr₀⟩ :=
      filteredRoundingEnvelope_spec (B i) (X i) (L i) (P i) (fun b => (grid i b).2)
    change FilteredRoundingGrid (H i) (den i) (pre ++ [a]).length _
    rw [List.length_append, List.length_singleton]
    exact filteredRoundingGrid_update (B i) (X i) (L i) (P i) a y hH₀ hr₀ hB₀ hs₀ hX₀ hL₀ hP₀ prev
      (fun k t => (cert k t).1) (fun k t => (cert k t).2.trans (hErr₀ a))
  · let Ω := Γ.ext (fun i => α i × V i)
      (fun i q => ∃ pre post, lst i = pre ++ q.1 :: post ∧ Good i pre q.2)
    exact smoothSquareTrial_feas (Γ := Ω) cs hp.weaken hn.weaken
      hδ.weaken hν.weaken roomBound.weaken hT.weaken ho.weaken hx.weaken hX.weaken
      hG.weaken hρ.weaken Poly.var.fst Poly.var.snd

private abbrev α (i : Γ.ι) := Path (ν i) (ν i)
private noncomputable abbrev r (i : Γ.ι) := Enumeration.card (SST (ν i))
private noncomputable abbrev s (i : Γ.ι) (a : α (ν := ν) i) := Enumeration.card (SST a.shape)

private theorem smoothSquareTolerance_pos {p n m : ℕ} {e t : ℚ}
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
theorem smoothSquare_feas (cs : ℕ)
    {F : Γ.ι → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)]
    {θ : ∀ i, Basis (Fin (n i)) ℚ (F i)} {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ} {one : ∀ i, Fin (n i) → ℚ}
    (table : ∀ i, IsMultiplicationTable (θ i) (T i))
    (oneCorrect : ∀ i, (θ i).equivFun.symm (one i) = 1)
    (U : ∀ i, LatData (F i) (Fin (δ i)))
    {x : ∀ i, WrittenLattice (n i) (δ i)}
    {G : ∀ i, WrittenSquareMajorants (n i) (s (ν := ν) i)}
    {scale : ∀ i, α (ν := ν) i → ℚ} (spos : ∀ i a, 0 < scale i a)
    (hp : Poly Γ p) (hp₀ : ∀ i, 0 < p i) (hn : PolyU Γ n) (hδ : PolyU Γ δ) (hν : Poly Γ ν)
    (roomBound : PBd Γ fun i => room (δ i) (2*(ν i).cols))
    (hT : Poly Γ T) (ho : Poly Γ one) (hx : Poly Γ x) (hG : Poly Γ G)
    (hScales : Poly Γ scale) :
    Feas Γ (fun _ => baseAns cs) fun i => smoothSquare (p i) (T i) (one i) (x i)
      (Enumeration.equiv (SST (ν i))) (fun a => Enumeration.equiv (SST a.shape)) (G i) (scale i) := by
  let fam := Maps.Family.path hν roomBound
  let e i := Enumeration.equiv (SST (ν i))
  let f (i : Γ.ι) (a : α (ν := ν) i) := Enumeration.equiv (SST a.shape)
  let ρ i := writtenSquareTolerances (n i*p i) (n i) (ν i) (scale i)
  let X i := nearX (∑ a, ρ i a)
  let H i := tableWrittenWeylMetric (T i) (one i) (x i).2 (ν i) (e i)
  have wide := hn.toPoly.nat_mul hp
  let hρ : Poly Γ ρ := writtenSquareTolerances_poly wide hn.toPoly hδ hν roomBound hScales
  have sum : Poly Γ fun i => ∑ a, ρ i a := by
    apply Poly.finset_sum (Poly.const (1 : ℚ)) (Poly.finset_univ fam.base.path)
    exact hρ.weaken.app Poly.var
  have sumPos (i : Γ.ι) : 0 < ∑ a, ρ i a := by
    have dim : 0 < n i := by rw [← Fintype.card_fin (n i), ← finrank_eq_card_basis (θ i)]; exact finrank_pos
    exact Finset.sum_pos (fun a _ => smoothSquareTolerance_pos (Nat.mul_pos dim (hp₀ i)) dim
      (epsRootSq_pos a) (spos i a)) Finset.univ_nonempty
  have hX : Poly Γ X := sum.nearX sumPos
  have hH : Poly Γ H := tableWrittenWeylMetric_poly hn hδ fam.base hT ho hx.snd
  have hr : PolyU Γ (r (ν := ν)) := fam.base.enum.enumCard
  have cap := periodRationalFormScale_poly hn hr hH (hX.rat_div (Poly.const 2))
  let run i := filteredRoundingLoop
    (smoothSquareTrial (p i) (T i) (one i) (x i) (e i) (f i) ((X i/2 : ℚ) • H i) (G i) (ρ i))
    (Finset.univ : Finset (α (ν := ν) i)).sort (fun _ _ _ => 0)
  let Δ := Γ.ext (fun i => WrittenSquareFunctionals (n i) (s (ν := ν) i)) fun i χ =>
    (run i).Out (baseAns cs) (some χ)
  have runTime : Feas Γ (fun _ => baseAns cs) run :=
    smoothSquareLoop_feas (ν := ν) cs table oneCorrect U hp hn hδ hν roomBound hT ho hx cap hG hρ
  unfold smoothSquare
  apply runTime.andThen
  apply Feas.step
  have b : Poly Δ fun q => 5/4 * X q.1 * (r (ν := ν) q.1 : ℚ) :=
    (((Poly.const (5/4 : ℚ)).rat_mul hX).rat_mul hr.toPoly.rat_natCast).weaken
  have rounded := writtenSquareRounded_poly (Γ := Δ) hn.weaken hν.weaken roomBound.weaken Poly.var
  have total := periodWrittenFormAdd_poly hn.weaken hr.weaken rounded
    (Poly.transpose (PolyEnum.fin hr).weaken rounded)
  exact (total.mk ((periodRationalFormScale_poly hn.weaken hr.weaken hH.weaken b).mk b)).some

end PrimeFiltration
