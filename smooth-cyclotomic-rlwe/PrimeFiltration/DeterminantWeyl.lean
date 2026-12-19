import PrimeFiltration.DeterminantInputCost
import QL.P01.Major.SpecialShapes
import QL.Lattice.Hermitian.Degree.Scaling

namespace PrimeFiltration.RankOne
open QL QL.P01 NumberField Matrix Shape Module

private theorem full_wedge_det {E : Type} [CommRing E] {g : ℕ} (h : g = 4)
    (T : Matrix (Fin 4) (Fin 4) E) (S : IndexSubset 4 g) :
    QL.wedge (fun j => T.col (Fin.castLE S.le j)) S = T.det := by
  subst g
  have e : S = head le_rfl := Subtype.ext (Finset.eq_univ_of_card _ (by simp))
  subst S
  rw [congrFun (wedge_col_castLE le_rfl T) (head le_rfl), col_apply, compound_apply,
    increasingList_head]
  rfl

private theorem ssVal_full {E : Type} [CommRing E] (T : Matrix (Fin 4) (Fin 4) E) (k : ℕ)
    (Q : SST (k • ω 4 4)) : ssVal (k • ω 4 4) T Q = T.det^k := by
  change (∏ i, QL.wedge (fun j => T.col (Fin.castLE (Q.1 i).le j)) (Q.1 i)) = _
  simp only [full_wedge_det (len_smul_ω le_rfl _), Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    cols_smul, cols_ω (by decide : 0 < 4) le_rfl, mul_one]

/-- The metric of the upstream determinant Weyl module is exactly the power
of the Gram determinant, in the single semistandard tableau coordinate. -/
theorem ssForm_full {E : Type} [CommRing E] (T : Matrix (Fin 4) (Fin 4) E) (k : ℕ)
    (Q Q' : SST (k • ω 4 4)) : ssForm (k • ω 4 4) T Q Q' = T.det^k := by
  have h := ssVal_ssForm (ν := k • ω 4 4) T 1 1
  rw [ssVal_one, transpose_one, one_mul, mul_one, ssVal_full] at h
  simpa [Subsingleton.elim Q (ssTop (k • ω 4 4)),
    Subsingleton.elim Q' (ssTop (k • ω 4 4)), single_dotProduct, mulVec_single_one, col_apply] using h

variable {E : Type} [Field E] [NumberField E]

/-- Reindex the single tableau by `Fin 1`, without rescaling its generator. -/
def determinantCoordinate (k : ℕ) : SST (k • ω 4 4) ≃ Fin 1 := Equiv.ofUnique _ _

/-- Exact identification with the upstream rectangular Weyl lattice, including
its carrier and metric, for every power (including zero). -/
theorem weyl_reindex_eq_powerLine (U : LatData E (Fin 4)) (h : E) (hh : h = U.T.det)
    (pos : ∀ v : Place E, 0 < v h) (k : ℕ) :
    ((U.weyl (k • ω 4 4)).lat.reindex (determinantCoordinate k)) =
      powerLine (∏ i, U.ideal i) h pos k := by
  have ideals (Q : SST (k • ω 4 4)) : (U.weyl (k • ω 4 4)).ideal Q = (∏ i, U.ideal i)^k := by
    rw [Subsingleton.elim Q (ssTop (k • ω 4 4))]
    change idealPow U.ideal (top (k • ω 4 4)).wt = _
    rw [wt_top, idealPow, ← Finset.prod_pow]
    apply Finset.prod_congr rfl
    intro i _
    congr 1
    have hi := i.isLt
    simp [Shape.coe_smul, Shape.ω_apply, hi]
  refine HermitianLattice.ext ?_ (Metric.ext (funext fun v => Matrix.ext fun i j => ?_))
  · ext x
    rw [HermitianLattice.mem_reindex]
    change (x ∘ determinantCoordinate k) ∈ directSumOfIdeals (U.weyl (k • ω 4 4)).ideal ↔
      x ∈ directSumOfIdeals (fun _ : Fin 1 => (∏ i, U.ideal i)^k)
    simp only [mem_directSumOfIdeals, ideals, Function.comp_apply]
    exact (determinantCoordinate k).forall_congr (fun _ => Iff.rfl)
  · change v (ssForm (k • ω 4 4) U.T _ _) = v (h^k)
    rw [ssForm_full, hh]

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin 2) ℚ F} {A : Fin 2 → Finset (ZMod p)}

variable [IsTotallyReal F]

theorem validDeterminantBatch_of_pseudoBasis (hz : IsPrimitiveRoot ζ p)
    (pres : IsPeriodPresentation ζ F θ A) {x : WrittenPseudoBasis 4} {U : LatData F (Fin 4)}
    (hx : PresentsPseudoBasis (θ := θ) x U) (D : ℕ) :
    ValidDeterminantBatch (p, x, ⟨D⟩) :=
  validBatch_of_line hz pres _ (∏ i, U.ideal i) (Finset.prod_ne_zero_iff.2 fun i _ => U.ne i)
    (determinantInput_span hz pres x.1 x.2 _ hx.basis) _ (determinantInput_pos hz pres hx) D

/-- Apply the existing majorization theorem to the actual rectangular Weyl
lattice in its single tableau coordinate. The scale uses the source degree. -/
theorem writtenDeterminant_majorized (hz : IsPrimitiveRoot ζ p)
    (pres : IsPeriodPresentation ζ F θ A) {x : WrittenPseudoBasis 4} {U : LatData F (Fin 4)}
    (hx : PresentsPseudoBasis (θ := θ) x U) (k : ℕ) (S : NLat F (Fin 1))
    (same : S.toHermitianLattice = (U.weyl (k • ω 4 4)).lat.reindex (determinantCoordinate k))
    (c : ℝ) (hc : 1 ≤ c) :
    let y := determinantInput p x
    let a := powerTriple p y.1 y.2 k
    let m : MForm F (Fin 1) :=
      ⟨formMatrix (θ.equivFun.symm a.1), formMatrix (θ.equivFun.symm a.2.1), a.2.2⟩
    S.IsMajorized m ∧ m.logBound ≤
      2 * (k * U.lat.deg) + (2 * Real.log (c * (p : ℝ) * 2 * Real.sqrt (Real.log 8)) + 12) := by
  have det : θ.equivFun.symm (determinantInput p x).2 = U.T.det :=
    (decode_detCoeff hz pres 4 x.2).trans (congrArg Matrix.det hx.gram)
  have hpos := determinantInput_pos hz pres hx
  have hsame := same.trans (weyl_reindex_eq_powerLine U _ det hpos k)
  have deg : S.deg = k * U.lat.deg := by
    rw [same, ((U.weyl (k • ω 4 4)).lat.rk_deg_reindex (determinantCoordinate k)).2,
      U.deg_weyl_top]
  rw [← deg]
  exact determinantPower_majorized hz pres _ _ (Finset.prod_ne_zero_iff.2 fun i _ => U.ne i)
    (determinantInput_span hz pres x.1 x.2 _ hx.basis) _ hpos k S hsame c hc

end PrimeFiltration.RankOne
