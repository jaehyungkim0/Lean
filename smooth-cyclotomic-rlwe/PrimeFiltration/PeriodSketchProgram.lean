import PrimeFiltration.PeriodSketchAcceptance

namespace PrimeFiltration.OneField
open QL QL.Descent Module NumberField Matrix Finset

private def periodLinearApply {n : ℕ} {I J : Type} [Fintype J]
    (T : Fin n → Fin n → Fin n → ℚ)
    (P : Matrix I J (Fin n → ℚ)) (x : J → Fin n → ℚ) : I → Fin n → ℚ :=
  fun i a => ∑ j, periodProduct T (P i j) (x j) a

private theorem periodLinearApply_poly {Γ : Ctx} {n : Γ.ι → ℕ} {I J : Γ.ι → Type}
    [∀ i, Enc (I i)] [∀ i, Enumeration (I i)] [∀ i, Enc.Injective (I i)] [∀ i, Enc (J i)] [∀ i, Enc.Injective (J i)]
    [∀ i, Fintype (J i)] [∀ i, Enumeration (J i)]
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {P : ∀ i, Matrix (I i) (J i) (Fin (n i) → ℚ)} {x : ∀ i, J i → Fin (n i) → ℚ}
    (hn : PolyEnum Γ fun i => Fin (n i)) (hI : PolyEnum Γ I) (hJ : PolyEnum Γ J)
    (hT : Poly Γ T) (hP : Poly Γ P) (hx : Poly Γ x) :
    Poly Γ fun i => periodLinearApply (T i) (P i) (x i) := by
  apply Poly.lam hI
  apply Poly.lam hn.weaken
  let Δ := (Γ.all I).all fun u => Fin (n u.1)
  let Δ' := Δ.ext (fun u => J u.1.1) fun _ j => j ∈ Finset.univ
  have i : Poly Δ' fun u => u.1.1.2.1 := Poly.var.weaken.weaken
  have a : Poly Δ' fun u => u.1.2.1 := Poly.var.weaken
  have j : Poly Δ' fun u => u.2.1 := Poly.var
  apply Poly.finset_sum (Poly.const (1 : ℚ)) (Poly.finset_univ hJ.weaken.weaken)
  exact (periodProduct_poly hT.weaken.weaken.weaken ((hP.weaken.weaken.weaken.app i).app j)
    (hx.weaken.weaken.weaken.app j)).app a

variable {p n r u : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ F} {A : Fin n → Finset (ZMod p)}

/-- Run the two tests of Lemma 22.18 with written coefficient matrices for
the transposed projection and the lift, and with their written metric caps. -/
def periodSketchAccept {n r u s : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (P : Matrix (Fin r × Fin r) (Fin r × Fin r) (Fin n → ℚ))
    (L : Matrix (Fin u × Fin u) (Fin r) (Fin n → ℚ))
    (B cap : Matrix (Fin r) (Fin r) (Fin n → ℚ))
    (liftCap : Matrix (Fin u) (Fin u) (Fin n → ℚ))
    (rows : Fin s → Fin r → Fin n → ℚ) : Prop :=
  let R := B - periodMeanSq T rows
  let projected := Matrix.ofPairs (periodLinearApply T P R.uncurry)
  periodAbsLe T projected cap ∧ ∀ l,
    periodAbsLe T (Matrix.ofPairs (periodLinearApply T L (rows l))) liftCap

theorem periodSketchAccept_poly {Γ : Ctx} {n r u s : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {P : ∀ i, Matrix (Fin (r i) × Fin (r i)) (Fin (r i) × Fin (r i)) (Fin (n i) → ℚ)}
    {L : ∀ i, Matrix (Fin (u i) × Fin (u i)) (Fin (r i)) (Fin (n i) → ℚ)}
    {B cap : ∀ i, Matrix (Fin (r i)) (Fin (r i)) (Fin (n i) → ℚ)}
    {liftCap : ∀ i, Matrix (Fin (u i)) (Fin (u i)) (Fin (n i) → ℚ)}
    {rows : ∀ i, Fin (s i) → Fin (r i) → Fin (n i) → ℚ}
    (hn : PolyEnum Γ fun i => Fin (n i)) (hr : PolyEnum Γ fun i => Fin (r i))
    (hu : PolyEnum Γ fun i => Fin (u i)) (hs : PolyU Γ s)
    (hT : Poly Γ T) (hP : Poly Γ P) (hL : Poly Γ L) (hB : Poly Γ B)
    (hcap : Poly Γ cap) (hLiftCap : Poly Γ liftCap) (hrows : Poly Γ rows) :
    Poly Γ fun i => periodSketchAccept (T i) (P i) (L i) (B i) (cap i) (liftCap i) (rows i) := by
  have hs' := PolyEnum.fin hs
  have cov := periodMeanSq_poly hn hr hs hT hrows
  have residue : Poly Γ fun i => (B i - periodMeanSq (T i) (rows i)).uncurry := by
    apply Poly.lam (hr.prod hr)
    apply Poly.lam hn.weaken
    let Δ := (Γ.all fun i => Fin (r i) × Fin (r i)).all fun v => Fin (n v.1)
    have pair : Poly Δ fun v => v.1.2.1 := Poly.var.weaken
    have k : Poly Δ fun v => v.2.1 := Poly.var
    exact (((hB.weaken.weaken.app pair.fst).app pair.snd).app k).rat_sub
      (((cov.weaken.weaken.app pair.fst).app pair.snd).app k)
  have project := periodLinearApply_poly hn (hr.prod hr) (hr.prod hr) hT hP residue
  have pform : Poly Γ fun i => Matrix.ofPairs
      (periodLinearApply (T i) (P i) (B i - periodMeanSq (T i) (rows i)).uncurry) := by
    apply Poly.lam hr
    apply Poly.lam hr.weaken
    simp only [Matrix.ofPairs_apply]
    poly
  let Δ := Γ.all fun i => Fin (s i)
  have row : Poly Δ fun v => rows v.1 v.2.1 := hrows.weaken.app Poly.var
  have lift := periodLinearApply_poly hn.weaken (hu.prod hu).weaken hr.weaken hT.weaken hL.weaken row
  have lform : Poly Δ fun v => Matrix.ofPairs (periodLinearApply (T v.1) (L v.1) (rows v.1 v.2.1)) := by
    apply Poly.lam hu.weaken
    apply Poly.lam hu.weaken.weaken
    simp only [Matrix.ofPairs_apply]
    poly
  exact (periodAbsLe_poly hT pform hcap).and'
    (Poly.forall_enum hs' (periodAbsLe_poly hT.weaken lform hLiftCap.weaken))

private theorem periodLinearApply_eq {I J : Type} [Fintype J]
    (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ F θ A)
    (size : ∀ i, (A i).card = finrank F K)
    (P : Matrix I J (Fin n → ℚ)) (x : J → Fin n → ℚ) (i : I) :
    let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
    θ.equivFun.symm (periodLinearApply T P x i) =
      (P.map θ.equivFun.symm *ᵥ fun j => θ.equivFun.symm (x j)) i := by
  let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
  have eq : periodLinearApply T P x i = ∑ j, periodProduct T (P i j) (x j) := by
    funext a
    simp only [periodLinearApply, Finset.sum_apply]
  change θ.equivFun.symm (periodLinearApply T P x i) = _
  rw [eq, map_sum]
  exact Finset.sum_congr rfl fun j _ => decode_periodProduct hz pres size (P i j) (x j)

/-- The written checks are equivalent to the field order tests for the
represented projection and lift. The projection is represented in the
same orientation as the row-vector action in `Calculus.proj`. -/
theorem periodSketchAccept_iff {s : ℕ} (hz : IsPrimitiveRoot ζ p)
    (pres : IsPeriodPresentation ζ F θ A) (size : ∀ i, (A i).card = finrank F K)
    (realField : ∀ w : F →+* ℂ, ∃ v : F →+* ℝ, w = Complex.ofRealHom.comp v)
    (P : Matrix (Fin r × Fin r) (Fin r × Fin r) (Fin n → ℚ))
    (L : Matrix (Fin u × Fin u) (Fin r) (Fin n → ℚ))
    (B cap : Matrix (Fin r) (Fin r) (Fin n → ℚ))
    (liftCap : Matrix (Fin u) (Fin u) (Fin n → ℚ)) (rows : Fin s → Fin r → Fin n → ℚ) :
    let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
    let read := θ.equivFun.symm
    let R := B.map read - (s : F)⁻¹ • ∑ l, sqf (fun j => read (rows l j))
    periodSketchAccept T P L B cap liftCap rows ↔
      AbsLe (Matrix.ofPairs (R.uncurry ᵥ* (P.map read)ᵀ)) (cap.map read) ∧
      ∀ l, AbsLe (Matrix.ofPairs (L.map read *ᵥ fun j => read (rows l j))) (liftCap.map read) := by
  let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
  let read := θ.equivFun.symm
  let residual := B - periodMeanSq T rows
  let R := B.map read - (s : F)⁻¹ • ∑ l, sqf (fun j => read (rows l j))
  have res : residual.map read = R := by
    have mapSub : residual.map read = B.map read - (periodMeanSq T rows).map read := by
      apply Matrix.ext
      intro i j
      simp only [residual, Matrix.map_apply, Matrix.sub_apply, map_sub]
    rw [mapSub, (show (periodMeanSq T rows).map read = _ from periodMeanSq_eq hz pres size rows)]
  have first : (Matrix.ofPairs (periodLinearApply T P residual.uncurry)).map read =
      Matrix.ofPairs (R.uncurry ᵥ* (P.map read)ᵀ) := by
    apply Matrix.ext
    intro i j
    rw [Matrix.map_apply, Matrix.ofPairs_apply, Matrix.ofPairs_apply, periodLinearApply_eq hz pres size]
    change ∑ k, read (P (i,j) k) * read (residual k.1 k.2) = _
    apply Finset.sum_congr rfl
    intro k _
    rw [show read (residual k.1 k.2) = R k.1 k.2 from congrFun₂ res k.1 k.2, mul_comm]
    rfl
  have second (l : Fin s) : (Matrix.ofPairs (periodLinearApply T L (rows l))).map read =
      Matrix.ofPairs (L.map read *ᵥ fun j => read (rows l j)) := by
    exact Matrix.ext fun i j => periodLinearApply_eq hz pres size L (rows l) (i,j)
  change periodAbsLe T _ cap ∧ (∀ l, periodAbsLe T _ liftCap) ↔ _
  apply and_congr
  · exact (periodAbsLe_iff hz pres size realField _ _).trans (by rw [first])
  · apply forall_congr'
    intro l
    exact (periodAbsLe_iff hz pres size realField _ _).trans (by rw [second])

end PrimeFiltration.OneField
