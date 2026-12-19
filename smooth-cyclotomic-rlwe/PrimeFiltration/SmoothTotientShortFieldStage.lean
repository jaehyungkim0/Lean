import PrimeFiltration.SmoothTotientShortArithmetic
import PrimeFiltration.SmoothTotientTowerForm

namespace PrimeFiltration

open QL Matrix Module NumberField OneField

/-- Compute the arithmetic of a field from its short integral basis in the
ambient power coordinates. -/
noncomputable def shortFieldStage (m n : ℕ) [NeZero m] (gs : List ℕ) :=
  let D := (of (shortFieldRows m n gs))ᵀ
  let T := subfieldProductTable (ambientProductTable m n) D
  (D, T, tableUnit T)

theorem shortFieldStage_poly {Γ : Ctx} {m n : Γ.ι → ℕ} [∀ i, NeZero (m i)]
    {gs : Γ.ι → List ℕ} (hm : PolyU Γ m) (hn : PolyU Γ n) (hg : Poly Γ gs) :
    Poly Γ fun i => shortFieldStage (m i) (n i) (gs i) := by
  have rows := shortFieldRows_poly hm hn hg
  have d : PolyU Γ (fun i => shortFieldDimension (m i) (n i) (gs i)) := by
    simpa only [Enumeration.card_eq, Fintype.card_fin] using rows.enum_of_fun.enumCard
  have D := Poly.transpose (PolyEnum.fin hn) rows
  have T := subfieldProductTable_poly hn d (ambientProductTable_poly hm hn) D
  exact D.mk (T.mk (tableUnit_poly d T))

theorem shortFieldStage_spec {m : ℕ} [NeZero m] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {m} ℚ K] {ζ : K} (root : IsPrimitiveRoot ζ m) (gs : List (ZMod m)ˣ) :
    let F := cyclotomicFixedField K gs
    let b := root.powerBasis ℚ
    let exps := gs.map fun u => u.val.val
    let d := shortFieldDimension m b.dim exps
    let data := shortFieldStage m b.dim exps
    ∃ C : Basis (Fin d) ℤ (𝓞 F),
      let c := C.localizationLocalization ℚ (nonZeroDivisors ℤ) F
      (∀ j, data.1.col j = b.basis.equivFun ((C j : F) : K)) ∧
      (∀ j (w : InfinitePlace F), w (c j) ≤ m) ∧
      IsMultiplicationTable c data.2.1 ∧ c.equivFun.symm data.2.2 = 1 ∧
      d = finrank ℚ F ∧ d ≤ m := by
  intro F b exps d data
  obtain ⟨C,cols,short⟩ := shortFieldRows_spec root gs
  let c := C.localizationLocalization ℚ (nonZeroDivisors ℤ) F
  have coords (j : Fin d) : data.1.col j = b.basis.equivFun ((C j : F) : K) := (cols j).symm
  have small (j : Fin d) (w : InfinitePlace F) : w (c j) ≤ m := by
    rw [Basis.localizationLocalization_apply]
    exact short j w
  have products : IsMultiplicationTable c data.2.1 :=
    subfieldProductTable_correct b.basis c F.val (ambientProductTable_correct root)
      (fun j => (coords j).trans (by rw [Basis.localizationLocalization_apply]; rfl))
  have unit : c.equivFun.symm data.2.2 = 1 := by
    change c.equivFun.symm (tableUnit data.2.1) = 1
    rw [tableUnit_correct products, LinearEquiv.symm_apply_apply]
  have rank : d = finrank ℚ F := by
    simpa using (finrank_eq_card_basis c).symm
  have ml := finrank_mul_finrank ℚ F K
  rw [IsCyclotomicExtension.Rat.finrank m K] at ml
  have le : finrank ℚ F ≤ finrank ℚ F * finrank F K := Nat.le_mul_of_pos_right _ finrank_pos
  exact ⟨C,coords,small,products,unit,rank,(rank.trans_le (le.trans ml.le)).trans (Nat.totient_le _)⟩

end PrimeFiltration
