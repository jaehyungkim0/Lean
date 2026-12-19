import PrimeFiltration.PeriodProductList
import PrimeFiltration.PeriodWeylMetric
import PrimeFiltration.PeriodQuadricLowData
import QL.P01.Maps.Under

namespace PrimeFiltration.OneField

open QL QL.Shape QL.Weyl Matrix Module NumberField

noncomputable abbrev writtenShapeRank {δ : ℕ} (ν : Shape δ) : ℕ :=
  Enumeration.card (SST ν)

abbrev WrittenWeylForm (n δ : ℕ) : Type :=
  Σ ν : Shape δ, WrittenCovariance (n := n) (r := writtenShapeRank ν)

/-- Evaluate a written form on two rational flag matrices. -/
noncomputable def writtenWeylValue {n δ : ℕ} (a : WrittenWeylForm n δ)
    (γ γ' : Matrix (Fin δ) (Fin δ) ℚ) : Fin n → ℚ :=
  let e := Enumeration.equiv (SST a.1)
  ∑ j, ∑ k, (ssVal a.1 γ (e j) * ssVal a.1 γ' (e k)) • a.2 j k

noncomputable def decodeWeylForm {n δ : ℕ} {E : Type} [Field E] [NumberField E]
    (θ : Basis (Fin n) ℚ E) (a : WrittenWeylForm n δ) : ShapeForm δ E :=
  ⟨a.1, decodeTableauForm θ (Enumeration.equiv (SST a.1)) a.2⟩

theorem decode_writtenWeylValue {n δ : ℕ} {E : Type} [Field E] [NumberField E]
    (θ : Basis (Fin n) ℚ E) (a : WrittenWeylForm n δ) (γ γ' : Matrix (Fin δ) (Fin δ) ℚ) :
    θ.equivFun.symm (writtenWeylValue a γ γ') =
      ssVal a.1 (γ.map (Rat.cast : ℚ → E)) ⬝ᵥ (decodeWeylForm θ a).2 *ᵥ
        ssVal a.1 (γ'.map (Rat.cast : ℚ → E)) := by
  let e := Enumeration.equiv (SST a.1)
  rw [show ssVal a.1 (γ.map (Rat.cast : ℚ → E)) =
    (Rat.cast : ℚ → E) ∘ ssVal a.1 γ from ssVal_map (ν := a.1) (Rat.castHom E) γ,
    show ssVal a.1 (γ'.map (Rat.cast : ℚ → E)) =
    (Rat.cast : ℚ → E) ∘ ssVal a.1 γ' from ssVal_map (ν := a.1) (Rat.castHom E) γ']
  simp only [writtenWeylValue, map_sum, map_smul, Rat.smul_def, Rat.cast_mul, dotProduct, Matrix.mulVec,
    Function.comp_apply, Finset.mul_sum]
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun j _ => ?_
  let term (k : SST a.1) := (ssVal (R := ℚ) a.1 γ (e j) : E) *
    ((decodeWeylForm θ a).2 (e j) k * (ssVal (R := ℚ) a.1 γ' k : E))
  change _ = ∑ k, term k
  rw [← e.sum_comp term]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [term, decodeWeylForm, decodeTableauForm, e, Equiv.symm_apply_apply]
  ring

/-- Compute a product directly at the flags of the combined shape, then
return to its semistandard tableau basis. -/
noncomputable def writtenWeylFormProduct {n δ : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (ν : Shape δ) (l : List (WrittenWeylForm n δ)) :
    WrittenCovariance (n := n) (r := writtenShapeRank ν) :=
  let e := Enumeration.equiv (SST ν)
  let inv := ((Weyl.flagY ν)⁻¹).submatrix e e
  let γ a := Weyl.gam ν ℚ (e a)
  periodRationalPullback (Matrix.of fun a b =>
    periodProductList T (l.map fun f => writtenWeylValue f (γ a) (γ b))) inv inv

variable {p n δ : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ F} {A : Fin n → Finset (ZMod p)}

set_option maxHeartbeats 1400000 in
theorem writtenWeylFormProduct_characterize (hz : IsPrimitiveRoot ζ p)
    (pres : IsPeriodPresentation ζ F θ A) (size : ∀ i, (A i).card = finrank F K)
    (ν : Shape δ) (l : List (WrittenWeylForm n δ)) (G : Matrix (SST ν) (SST ν) F)
    (value : ∀ γ γ' : Matrix (Fin δ) (Fin δ) F,
      ssVal ν γ ⬝ᵥ G *ᵥ ssVal ν γ' =
        (l.map fun a => ssVal a.1 γ ⬝ᵥ (decodeWeylForm θ a).2 *ᵥ ssVal a.1 γ').prod) :
    let T := periodMultiplicationTable p (fun a => (A a).image ZMod.val)
    let e := Enumeration.equiv (SST ν)
    decodeTableauForm θ e (writtenWeylFormProduct T ν l) = G := by
  intro T e
  let Y := Matrix.of fun (a b : SST ν) => ssVal ν (Weyl.gam ν F a) ⬝ᵥ G *ᵥ ssVal ν (Weyl.gam ν F b)
  let γ a := Weyl.gam ν ℚ (e a)
  let M := Matrix.of fun (a b : Fin (writtenShapeRank ν)) =>
    periodProductList T (l.map fun f => writtenWeylValue f (γ a) (γ b))
  let inv := ((Weyl.flagY ν)⁻¹).submatrix e e
  change decodeTableauForm θ e (periodRationalPullback M inv inv) = G
  apply decodeTableauForm_of_matrix θ e
  have values : M.map θ.equivFun.symm = Y.submatrix e e := by
    apply Matrix.ext
    intro i j
    change θ.equivFun.symm (periodProductList T (l.map fun a => writtenWeylValue a (γ i) (γ j))) =
      ssVal ν (Weyl.gam ν F (e i)) ⬝ᵥ G *ᵥ ssVal ν (Weyl.gam ν F (e j))
    rw [decode_periodProductList hz pres size, List.map_map, value]
    apply congrArg List.prod
    apply List.map_congr_left
    intro a _
    rw [Function.comp_apply, decode_writtenWeylValue, ← gam_map ν (Rat.castHom F),
      ← gam_map ν (Rat.castHom F)]
    rfl
  have back : inv.map (Rat.cast : ℚ → F) = (Weyl.flagInv ν F).submatrix e e := rfl
  rw [periodRationalPullback_eq, values, back]
  nth_rw 1 [show G = (Weyl.flagInv ν F)ᵀ * Y * Weyl.flagInv ν F from eq_conj_flagInv G]
  simp only [Matrix.submatrix_mul_equiv, Matrix.transpose_submatrix]

theorem writtenWeylFormProduct_eq (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ F θ A)
    (size : ∀ i, (A i).card = finrank F K) (l : List (WrittenWeylForm n δ)) :
    let T := periodMultiplicationTable p (fun a => (A a).image ZMod.val)
    let ν := ((l.map (decodeWeylForm θ)).map Sigma.fst).sum
    let e := Enumeration.equiv (SST ν)
    decodeTableauForm θ e (writtenWeylFormProduct T ν l) = formProd (l.map (decodeWeylForm θ)) := by
  intro T ν e
  apply writtenWeylFormProduct_characterize hz pres size
  intro γ γ'
  rw [ssVal_formProd, List.map_map]
  rfl

end PrimeFiltration.OneField
