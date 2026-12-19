import PrimeFiltration.PeriodWeylIdeals
import PrimeFiltration.PeriodBirdDeterminantCost
import PrimeFiltration.PeriodDeterminantDescent

namespace PrimeFiltration.RankOne
open QL QL.P01 QL.Shape OneField Matrix Module NumberField

/-- Extract the full determinant line using the product of the source
ideals and the field determinant of the source metric. -/
noncomputable def writtenDeterminantUniform {n d : ℕ}
    (T : Fin n → Fin n → Fin n → ℚ) (x : WrittenLattice n d) : WrittenLattice n 1 :=
  let I := writtenWeightIdeal T x (fun _ => 1)
  let H := periodBirdDetCoeff T x.2
  (fun _ => I, fun _ _ => H)

theorem writtenDeterminantUniform_poly {Γ : Ctx} {n d : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ} {x : ∀ i, WrittenLattice (n i) (d i)}
    (hn : PolyU Γ n) (hd : PolyU Γ d) (hT : Poly Γ T) (hx : Poly Γ x) :
    Poly Γ fun i => writtenDeterminantUniform (T i) (x i) := by
  have weights : Poly Γ fun i (_ : Fin (d i)) => (1 : ℕ) :=
    Poly.lam (PolyEnum.fin hd) (Poly.const (1 : ℕ))
  have ideal := writtenWeightIdeal_poly hn hd hT hx weights (PBd.const 1) (by simp)
  have det := periodBirdDetCoeff_poly hn hd hT hx.snd
  exact (Poly.lam PolyEnum.const ideal.weaken).mk
    (Poly.lam PolyEnum.const (Poly.lam PolyEnum.const det.weaken.weaken))

private theorem wedge_top_det {E : Type} [CommRing E] {d g : ℕ} (h : g = d)
    (T : Matrix (Fin d) (Fin d) E) (S : IndexSubset d g) :
    QL.wedge (fun j => T.col (Fin.castLE S.le j)) S = T.det := by
  subst g
  have eq : S = head le_rfl := Subtype.ext ((Finset.eq_univ_of_card _ (by simp)).trans (Finset.eq_univ_of_card _ (by simp)).symm)
  subst S
  rw [congrFun (wedge_col_castLE le_rfl T) (head le_rfl), col_apply, compound_apply, increasingList_head]
  rfl

private theorem ssVal_top_det {E : Type} [CommRing E] {d : ℕ} (hd : 0 < d)
    (T : Matrix (Fin d) (Fin d) E) (k : ℕ) (Q : SST (k • ω d d)) :
    ssVal (k • ω d d) T Q = T.det^k := by
  change (∏ i, QL.wedge (fun j => T.col (Fin.castLE (Q.1 i).le j)) (Q.1 i)) = _
  simp only [wedge_top_det (len_smul_ω le_rfl _), Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    cols_smul, cols_ω hd le_rfl, mul_one]

theorem ssForm_top_det {E : Type} [CommRing E] {d : ℕ} (hd : 0 < d)
    (T : Matrix (Fin d) (Fin d) E) (k : ℕ) (Q Q' : SST (k • ω d d)) :
    ssForm (k • ω d d) T Q Q' = T.det^k := by
  have h := ssVal_ssForm (ν := k • ω d d) T 1 1
  rw [ssVal_one, transpose_one, one_mul, mul_one, ssVal_top_det hd] at h
  simpa [Subsingleton.elim Q (ssTop (k • ω d d)), Subsingleton.elim Q' (ssTop (k • ω d d)),
    single_dotProduct, mulVec_single_one, col_apply] using h

/-- The unique full-height rectangular tableau is the determinant coordinate. -/
def uniformDeterminantCoordinate (d k : ℕ) : SST (k • ω d d) ≃ Fin 1 := Equiv.ofUnique _ _

variable {p n d : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ F} {A : Fin n → Finset (ZMod p)}

set_option maxHeartbeats 1300000 in
theorem writtenDeterminantUniform_spec (hz : IsPrimitiveRoot ζ p)
    (pres : IsPeriodPresentation ζ F θ A) (size : ∀ i, (A i).card = finrank F K)
    (x : WrittenLattice n d) (U : LatData F (Fin d)) (hx : IsEncodingOf θ x U.lat)
    (hd : 0 < d) (v₀ : Place F) :
    let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
    let y := writtenDeterminantUniform T x
    Submodule.span ℤ (Set.range (idealVector θ y 0)) =
      ((∏ i, U.ideal i : FractionalIdealOf F) : Submodule (RingOfIntegers F) F).restrictScalars ℤ ∧
      θ.equivFun.symm (y.2 0 0) = U.T.det := by
  let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
  let y := writtenDeterminantUniform T x
  have ideal := writtenWeightIdeal_eq hz pres size x U hx hd (fun _ => 1)
  dsimp only at ideal
  constructor
  · change Submodule.span ℤ (Set.range fun j : Fin n => θ.equivFun.symm
      (fun a => (writtenWeightIdeal T x (fun _ => 1)).2 j a / (writtenWeightIdeal T x (fun _ => 1)).1)) = _
    simpa only [idealPow, pow_one] using ideal
  · change θ.equivFun.symm (periodBirdDetCoeff T x.2) = _
    exact (decode_periodBirdDetCoeff hz pres size x.2).trans (congrArg _ (writtenLatDataMetric_eq x U hx v₀))

/-- The written determinant identifies every intrinsic determinant-line
power in any positive lattice rank. -/
theorem writtenDeterminantUniform_weyl (hz : IsPrimitiveRoot ζ p)
    (pres : IsPeriodPresentation ζ F θ A) (size : ∀ i, (A i).card = finrank F K)
    (x : WrittenLattice n d) (U : LatData F (Fin d)) (hx : IsEncodingOf θ x U.lat)
    (hd : 0 < d) (v₀ : Place F) (k : ℕ) :
    let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
    let H := θ.equivFun.symm ((writtenDeterminantUniform T x).2 0 0)
    ∃ positive : ∀ v : Place F, 0 < v H,
      (U.weyl (k • ω d d)).lat.reindex (uniformDeterminantCoordinate d k) =
        powerLine (∏ i, U.ideal i) H positive k := by
  let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
  let H := θ.equivFun.symm ((writtenDeterminantUniform T x).2 0 0)
  let e := uniformDeterminantCoordinate d k
  have h : H = U.T.det := (writtenDeterminantUniform_spec hz pres size x U hx hd v₀).2
  have positive (v : Place F) : 0 < v H := by
    rw [h, RingHom.map_det]
    exact (U.pos v).det_pos
  refine ⟨positive, HermitianLattice.ext ?_ (Metric.ext (funext fun v => Matrix.ext fun i j => ?_))⟩
  · have ideals (Q : SST (k • ω d d)) : (U.weyl (k • ω d d)).ideal Q = (∏ i, U.ideal i)^k := by
      rw [Subsingleton.elim Q (ssTop (k • ω d d))]
      change idealPow U.ideal (top (k • ω d d)).wt = _
      rw [wt_top, idealPow, ← Finset.prod_pow]
      apply Finset.prod_congr rfl
      intro i _
      congr 1
      have hi := i.isLt
      simp [Shape.coe_smul, Shape.ω_apply, hi]
    ext z
    rw [HermitianLattice.mem_reindex]
    change (z ∘ e) ∈ directSumOfIdeals (U.weyl (k • ω d d)).ideal ↔
      z ∈ directSumOfIdeals (fun _ : Fin 1 => (∏ i, U.ideal i)^k)
    simp only [mem_directSumOfIdeals, ideals, Function.comp_apply]
    exact e.forall_congr (fun _ => Iff.rfl)
  · change v (ssForm (k • ω d d) U.T _ _) = v (H^k)
    rw [ssForm_top_det hd, h]

end PrimeFiltration.RankOne
