import SubexponentialFiltration.PlaneSeed
import PrimeFiltration.PeriodFormUnpullSemantic

namespace SubexponentialFiltration

open QL QL.P01 PrimeFiltration OneField Matrix Module NumberField
open scoped MatrixOrder

theorem seedUnpull_accept {n : ℕ} {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    {θ : Basis (Fin n) ℚ F} {T : Fin n → Fin n → Fin n → ℚ}
    (hT : IsMultiplicationTable θ T) (B : Basis (Fin n) ℤ (𝓞 F)) (hB : ∀ i, (B i : F) = θ i)
    (x : WrittenLattice n 2) (U : LatData F (Fin 2)) (hx : IsEncodingOf θ x U.lat)
    (v₀ : Place F) (P H : WrittenPlaneForm n) (V : LatData F (Fin 2))
    (inj : Function.Injective (P.map θ.equivFun.symm).mulVec)
    (pull : V.lat = U.lat.pull (P.map θ.equivFun.symm) inj)
    {A X lo hi : ℚ} (low : 1/3 ≤ lo) (high : hi ≤ A*X)
    (integral : V.lat.HasIntegralValues (H.map θ.equivFun.symm))
    (lower : TotLe ((lo : F) • V.T) (H.map θ.equivFun.symm))
    (upper : TotLe (H.map θ.equivFun.symm) ((hi : F) • V.T)) :
    generalFormAccept T x A X (tableFormUnpull T P H) := by
  let C := P.map θ.equivFun.symm
  let Y := H.map θ.equivFun.symm
  let W := (tableFormUnpull T P H).map θ.equivFun.symm
  have eq : W = C⁻¹ᵀ * (Y*C⁻¹) := tableFormUnpull_spec hT P H inj
  have form : V.T = Cᵀ * (U.T*C) := by
    have gram := U.over.pullBack C inj v₀
    rw [Matrix.mul_assoc] at gram
    change ((U.lat.pull C inj).metric.gram v₀) = (Cᵀ*(U.T*C)).map v₀ at gram
    rw [← pull] at gram
    exact Matrix.map_injective v₀.injective ((V.over v₀).symm.trans gram)
  have lp : (0 : ℝ) < lo := Rat.cast_pos.mpr (lt_of_lt_of_le (by norm_num) low)
  have pos : TotPos Y := fun v => ((V.pos v).smul lp).of_le ((smul_totLe_iff.mp lower) v)
  have int : (U.lat.pull C inj).IsIntegralForm Y :=
    pull ▸ HermitianLattice.isIntegralForm_iff.mpr ⟨pos,integral⟩
  have values : U.lat.HasIntegralValues W := eq ▸ periodFormUnpull_integral U.lat C Y inj int
  have hiLo (v : Place F) :
      ((lo : ℝ) • U.T.map v ≤ W.map v) ∧ (W.map v ≤ (hi : ℝ) • U.T.map v) := by
    rw [eq]
    apply periodFormUnpull_order C U.T Y inj v
    · rw [← form]
      exact (smul_totLe_iff.mp lower) v
    · rw [← form]
      exact (totLe_smul_iff.mp upper) v
  have loW : TotLe (((1/3 : ℚ) : F) • U.T) W := by
    exact (U.pos.smul_mono low).trans (smul_totLe_iff.mpr fun v => (hiLo v).1)
  have hiW : TotLe W ((↑(A*X) : F) • U.T) :=
    (totLe_smul_iff.mpr fun v => (hiLo v).2).trans (U.pos.smul_mono high)
  have posW : TotPos W := fun v => ((U.pos v).smul (by norm_num : (0 : ℝ) < ((1/3 : ℚ) : ℝ))).of_le
    ((smul_totLe_iff.mp loW) v)
  exact (generalFormAccept_iff hT B hB x U hx v₀ _ A X (writtenParentRows_span x hx)).mpr
    ⟨HermitianLattice.isIntegralForm_iff.mpr ⟨posW,values⟩,loW,hiW⟩

end SubexponentialFiltration
