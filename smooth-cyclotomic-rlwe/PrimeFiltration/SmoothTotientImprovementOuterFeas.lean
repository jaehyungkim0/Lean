import PrimeFiltration.SmoothTotientImprovementOuterCost
import PrimeFiltration.SmoothTotientQuadricCost
import PrimeFiltration.PeriodQuadricProgramCost

namespace PrimeFiltration

open QL QL.P01 QL.Shape QL.Square QL.Descent Matrix Module NumberField OneField

variable {Γ : Ctx} {p n δ g j Θ D : Γ.ι → ℕ} [∀ i, NeZero (p i)] {hg : ∀ i, g i ∈ Set.Ioo 0 (δ i)}
  {K : Γ.ι → Type} [∀ i, Field (K i)] [∀ i, NumberField (K i)]
  [∀ i, IsCyclotomicExtension {p i} ℚ (K i)]
  {ζ : ∀ i, K i} {E : ∀ i, IntermediateField ℚ (K i)} [∀ i, IsTotallyReal (E i)]
  {θ : ∀ i, Basis (Fin (n i)) ℚ (E i)}

private abbrev α (i : Γ.ι) := AlphaEven (hg i) (2*j i)
private noncomputable abbrev width (i : Γ.ι) := Enumeration.card (SST ((2*j i) • ω (δ i) (g i)))
private noncomputable abbrev partWidth (i : Γ.ι) (a : α (hg := hg) (j := j) i) :=
  Enumeration.card (SST a.1.nu)
private noncomputable abbrev e (i : Γ.ι) := Enumeration.equiv (SST ((2*j i) • ω (δ i) (g i)))
private noncomputable abbrev f (i : Γ.ι) := Enumeration.equiv (SST (j i • ω (δ i) (g i)))
private noncomputable abbrev part (i : Γ.ι) (a : α (hg := hg) (j := j) i) :=
  Enumeration.equiv (SST a.1.nu)

set_option maxHeartbeats 5000000 in
/-- Uniform polynomial feasibility for the actual fixed-child outer
loop, under the same local shape and accuracy contracts as its specification. -/
theorem smoothImprovementOuter_feas (cs power : ℕ)
    (hz : ∀ i, IsPrimitiveRoot (ζ i) (p i))
    {basis : ∀ i, Basis (Fin (n i)) ℤ (𝓞 (E i))}
    (hBasis : ∀ i j, (basis i j : E i) = θ i j)
    {cols₀ : ∀ i, Matrix (Fin ((hz i).powerBasis ℚ).dim) (Fin (n i)) ℚ}
    (cols : ∀ i j, (cols₀ i).col j = ((hz i).powerBasis ℚ).basis.equivFun ((basis i j : E i) : K i))
    (short : ∀ i (v : Place (E i)) j, |v (basis i j : E i)| ≤ p i)
    (shortSum : ∀ i (v : Place (E i)), ∑ j, |v (θ i j)| ≤ (n i*p i : ℝ))
    {table : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    (hTable : ∀ i, IsMultiplicationTable (θ i) (table i))
    {one : ∀ i, Fin (n i) → ℚ}
    (hOne : ∀ i, (θ i).equivFun.symm (one i) = 1)
    (U : ∀ i, LatData (E i) (Fin (δ i))) (v₀ : ∀ i, Place (E i)) (hjMin : ∀ i, 2 ≤ j i)
    {x : ∀ i, WrittenLattice (n i) (δ i)} (hxU : ∀ i, IsEncodingOf (θ i) (x i) (U i).lat)
    {a₀ target : Γ.ι → ℚ} (tpos : ∀ i, 0 < target i)
    {initial : ∀ i, WrittenNormalizedMajorant (n i) (width (δ := δ) (g := g) (j := j) i)}
    (ready : ∀ i, (calculus (U i) (hg i) (j i)).L.IsMajorized
      ⟨decodeTableauForm (θ i) (e i) (initial i).1, decodeTableauForm (θ i) (e i) (initial i).2.1, (initial i).2.2⟩)
    {pieces : ∀ i, WrittenTableauMajorants (n i) (partWidth (hg := hg) (j := j) i)}
    (major : ∀ i (a : α (hg := hg) (j := j) i), MForm (E i) (SST a.1.nu))
    (good : ∀ i a, a ≠ ⊥ → ((calculus (U i) (hg i) (j i)).fil.L a).IsMajorized (major i a))
    (hp₀ : ∀ i a, a ≠ ⊥ → (pieces i a).1.map (θ i).equivFun.symm =
      (major i a).φ.submatrix (part (hg := hg) i a) (part (hg := hg) i a))
    (hpG : ∀ i a, a ≠ ⊥ → (pieces i a).2.map (θ i).equivFun.symm =
      (major i a).G.submatrix (part (hg := hg) i a) (part (hg := hg) i a))
    (topDim : ∀ i, width (δ := δ) (g := g) (j := j) i * n i ≤ D i)
    (subDim : ∀ i a, a ≠ ⊥ → partWidth (hg := hg) (j := j) i a * n i ≤ D i)
    (weighted : ∀ i, let C := calculus (U i) (hg i) (j i)
      ∑ a with a ≠ ⊥, (C.w a : ℝ) * Real.sqrt (major i a).s ≤ target i)
    (refBudget : ∀ i, let C := calculus (U i) (hg i) (j i)
      4 * latticeRoundingTheta (n i*p i) (finrank ℚ (E i)) C.nZ * (2 : ℝ)^C.t ≤ Θ i)
    (shapeBudget : ∀ i, let C := calculus (U i) (hg i) (j i)
      32 * periodQuadricErrorFactor (n i*p i) (finrank ℚ (E i)) C.nZ ≤ Θ i)
    (quality : ∀ i, let b := sketchBatchSize (n i) (3*nZ (δ i) (2*j i)) (tg (δ i) (g i)) (cLow (δ i))
      6*tableauRoundCount (width (δ := δ) (g := g) (j := j) i) (cLow (δ i))*b^2 + 1 ≤ Θ i)
    (lo : ∀ i, 1 ≤ a₀ i) (hi : ∀ i, a₀ i ≤ Θ i) (dyadic : ∀ i, IsPow2 (Θ i : ℚ))
    (countBudget : ∀ i, (131072*(n i)^3*(p i)^2)^2 ≤ Θ i)
    (tailBudget : ∀ i, let C := calculus (U i) (hg i) (j i)
      2^(2*C.t)*Real.log (80*(finrank ℚ (E i) : ℝ)*C.nZ)*
        (128*((n i*p i : ℕ) : ℝ)^2*(finrank ℚ (E i) : ℝ)^2) ≤ Θ i)
    (laws : ∀ i, Laws (writtenPlaneSig (n i))) (failure : Γ.ι → ℝ)
    (plane : ∀ i t, ∀ μ ∈ laws i (writtenImprovementPlaneQuery (Θ i) t),
      μ.prob {a | ¬WrittenPlaneReply.Correct (θ i) (Θ i) (dyadic i) (a₀ i) t a} ≤ failure i)
    (accurate : ∀ i, failure i ≤ 1/32)
    {attempts : Γ.ι → ℕ} (hAttempts : PolyU Γ attempts)
    (hp : PolyU Γ p) (hN : PolyU Γ fun i => ((hz i).powerBasis ℚ).dim) (hn : PolyU Γ n) (hδ : PolyU Γ δ) (hg' : Poly Γ g) (hj : PolyU Γ j)
    (hΘ : Poly Γ Θ) (roomBound : PBd Γ fun i => room (δ i) (2*(2*j i)))
    (hBatch : PolyU Γ fun i => sketchBatchSize (n i) (3*nZ (δ i) (2*j i)) (tg (δ i) (g i)) (cLow (δ i)))
    (hCols : Poly Γ cols₀) (hTablePoly : Poly Γ table) (ho : Poly Γ one) (hx : Poly Γ x)
    (ha₀ : Poly Γ a₀) (hTarget : Poly Γ target) (hInit : Poly Γ initial) (hPieces : Poly Γ pieces)
    (hScales : Poly Γ fun i a => (major i a).s) :
    Feas Γ (fun i => (baseAns cs).add (writtenPlaneAnswers (n i) power)) fun i =>
      smoothImprovementOuter (p i) (Θ i) (attempts i) (cols₀ i) (table i) (one i) (x i)
        (e i) (f i) (part (hg := hg) i) (a₀ i) (target i) (initial i) (pieces i) (fun a => (major i a).s) := by
  classical
  let r := width (δ := δ) (g := g) (j := j)
  let W i := WrittenNormalizedMajorant (n i) (r i)
  let decode (i : Γ.ι) (c : W i) : MForm (E i) (SST ((2*j i) • ω (δ i) (g i))) :=
    ⟨decodeTableauForm (θ i) (e i) c.1, decodeTableauForm (θ i) (e i) c.2.1, c.2.2⟩
  let Good (i : Γ.ι) (c : W i) := (calculus (U i) (hg i) (j i)).L.IsMajorized (decode i c)
  let stop i := (Θ i : ℚ)^22*target i
  let T i := (tableWrittenWeylLattice (table i) (one i) (x i) ((2*j i) • ω (δ i) (g i)) (e i)).2
  let I i := SmoothTotientImprovementOuterInvariant (n i * p i) (Θ i) (table i) (T i) (a₀ i) (target i) (initial i) (Good i)
  let B := Γ.ext W I
  let Δ := B.sub fun q => ¬q.2.1.2.2 ≤ stop q.1
  have large (i : Γ.ι) : 264 ≤ Θ i := by
    have np : 0 < n i := by
      rw [← Fintype.card_fin (n i), ← finrank_eq_card_basis (θ i)]
      exact finrank_pos
    have pp := NeZero.pos (p i)
    have h : 131072 ≤ 131072*(n i)^3*(p i)^2 := by
      have h₁ := pow_pos np 3
      have h₂ := pow_pos pp 2
      exact (Nat.le_mul_of_pos_right _ h₁).trans (Nat.le_mul_of_pos_right _ h₂)
    exact (show 264 ≤ 131072^2 by decide).trans ((Nat.pow_le_pow_left h 2).trans (countBudget i))
  have two (i : Γ.ι) : 2 ≤ Θ i := (by decide : 2 ≤ 264).trans (large i)
  have hPos (i : Γ.ι) : 0 < Θ i := (by decide : 0 < 264).trans_le (large i)
  have readEq (i : Γ.ι) (F : WrittenCovariance (n := n i) (r := r i)) :
      F.map (θ i).equivFun.symm = (decodeTableauForm (θ i) (e i) F).submatrix (e i) (e i) := by
    apply Matrix.ext
    intro a b
    simp only [decodeTableauForm, Matrix.map_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
  have mass (i : Γ.ι) (c : W i) (above : ¬c.2.2 ≤ stop i) :
      ∑ a with a ≠ ⊥, ((calculus (U i) (hg i) (j i)).w a : ℝ) * Real.sqrt (major i a).s ≤
        periodQuadricMass (Θ i) c.2.2 := by
    refine (weighted i).trans (Rat.cast_le.2 ?_)
    have positive : (0 : ℚ) < Θ i := Nat.cast_pos.2 (hPos i)
    apply (le_div_iff₀ (pow_pos positive 22)).2
    rw [mul_comm]
    exact (lt_of_not_ge above).le
  apply smoothImprovementOuter_feas_of (hg := hg) cs power hAttempts hp.toPoly hΘ hn hδ hg' hj roomBound
    hTablePoly ho hx ha₀ hTarget hInit two tpos Good ready (fun i => (ready i).s_pos.le)
  · intro i c valid le
    exact tableImprovementOuterLattice_bounds (hTable i) (one i) (hOne i) (basis i) (hBasis i)
      (x i) (U i) (hxU i) (v₀ i) (hg i) (e i) c _ le valid
  · intro i c valid above v out
    have cert := smoothImprovementRound_spec (hz i) (basis i) (hBasis i) (shortSum i) (cols₀ i) (cols i) (short i)
      (hTable i) (one i) (hOne i)
      (x i) (U i) (hxU i) (v₀ i) (hjMin i) (e i) (f i) (part (hg := hg) i)
      c.1 c.2.1 (decode i c) (pieces i) (major i) (hPos i) valid (good i)
      (readEq i _) (readEq i _) (hp₀ i) (hpG i) (topDim i) (subDim i) (mass i c above)
      (refBudget i) (shapeBudget i) (quality i) (lo i) (hi i) (dyadic i)
      (countBudget i) (tailBudget i) (laws i) (failure i) (plane i) (accurate i)
      ((baseAns cs).add (writtenPlaneAnswers (n i) power))
    exact (cert.1.sure _ out (.inl v) rfl).1
  · let base (q : Δ.ι) := q.1.1
    let m (q : Δ.ι) := q.1.2.1
    have state : Poly B fun q => q.2.1 := Poly.var
    have written : Poly Δ m := state.weakenSub
    have inContext : Δ.Le Γ base := Ctx.Le.refl.ext.sub
    have mScale : Poly Δ fun q => (decode (base q) (m q)).s := written.snd.snd
    have qMass (q : Δ.ι) : let C := calculus (U (base q)) (hg (base q)) (j (base q))
      ∑ a with a ≠ ⊥, (C.w a : ℝ) * Real.sqrt (major (base q) a).s ≤
        periodQuadricMass (Θ (base q)) (decode (base q) (m q)).s := by
      simpa only [decode] using mass (base q) (m q) q.2
    exact smoothQuadric_feas (Γ := Δ)
      (p := fun q => p (base q)) (n := fun q => n (base q)) (δ := fun q => δ (base q))
      (g := fun q => g (base q)) (j := fun q => j (base q)) (Θ := fun q => Θ (base q))
      (D := fun q => D (base q)) (hg := fun q => hg (base q))
      (K₀ := fun q => K (base q)) (E := fun q => E (base q)) (θ := fun q => θ (base q))
      (ζ := fun q => ζ (base q)) (T := fun q => table (base q))
      (x := fun q => x (base q)) (a₀ := fun q => (m q).1) (G := fun q => (m q).2.1)
      (pieces := fun q => pieces (base q)) cs
      (fun q => hz (base q)) (fun q => hBasis (base q)) (fun q => cols (base q)) (fun q => short (base q))
      (fun q => hTable (base q)) (fun q => hOne (base q))
      (fun q => U (base q)) (fun q => v₀ (base q)) (fun q => hjMin (base q)) (fun q => hxU (base q))
      (fun q => decode (base q) (m q)) (fun q => major (base q)) (fun q => hPos (base q))
      (fun q => q.1.2.2.1) (fun q => good (base q))
      (fun q => readEq (base q) _) (fun q => readEq (base q) _)
      (fun q => hp₀ (base q)) (fun q => hpG (base q)) (fun q => topDim (base q)) (fun q => subDim (base q))
      qMass (fun q => refBudget (base q)) (fun q => shapeBudget (base q))
      (hp.le inContext) (hN.le inContext) (hn.le inContext) (hδ.le inContext) (hg'.le inContext)
      (hj.le inContext) (hΘ.le inContext) (roomBound.le inContext) (hBatch.le inContext)
      (hCols.le inContext) (hTablePoly.le inContext) (ho.le inContext) (hx.le inContext) written.fst written.snd.fst
      (hPieces.le inContext) mScale (hScales.le inContext)

end PrimeFiltration
