import PrimeFiltration.PeriodModificationPseudoBasis
import PrimeFiltration.PeriodCanonicalIdeal
import PrimeFiltration.PeriodModificationGram
import QL.Lattice.Hermitian.Module.PseudoBasis

namespace PrimeFiltration.OneField

open QL QL.P01 Matrix Module NumberField

/-- The columns of the written frame, and the modified lattice in that frame. -/
noncomputable def periodModificationRecode {n δ : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (G : Matrix (Fin δ) (Fin δ) (Fin n → ℚ)) (X : Submodule ℤ (Fin δ → Fin n → ℚ)) :
    Matrix (Fin δ) (Fin δ) (Fin n → ℚ) × WrittenLattice n δ :=
  let R := (Matrix.of (fun i => periodPrefixVector T X i))ᵀ
  (R, (fun i => periodCanonicalIdeal (.of (periodPrefixIdealRows X i))),
    periodFieldMatMul T Rᵀ (periodFieldMatMul T G R))

variable {p n δ : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ F} {A : Fin n → Finset (ZMod p)}

set_option maxHeartbeats 2400000 in
/-- The recoding of an elementary modification is an encoding of its
metric pullback along the frame computed by the written procedure. -/
theorem periodModificationRecode_spec (hp : 2 < p) (hz : IsPrimitiveRoot ζ p)
    (pres : IsPeriodPresentation ζ F θ A) (size : ∀ i, (A i).card = finrank F K)
    (U : LatData F (Fin δ)) (x : WrittenLattice n δ) (hx : IsEncodingOf θ x U.lat)
    (M : Matrix (Fin δ) (Fin δ) (ZMod p)) (v₀ : Place F) :
    let q := periodResiduePrime hp hz F
    let T := periodMultiplicationTable p (fun a => (A a).image ZMod.val)
    let counts := fun a => (A a).card
    let read := periodReadTableau θ (Equiv.refl (Fin δ))
    let basis := writtenPeriodResidueBasis p counts T x
    let S := periodRowSubspace q U.lat.carrierModule (fun i => read (basis i)) M
    let X := writtenPeriodModification counts T x M
    let R := periodModificationRecode T x.2 X
    let B := R.1.map θ.equivFun.symm
    ∃ (hB : Function.Injective B.mulVec) (U' : LatData F (Fin δ)),
      U'.lat = (U.lat.modif q S).pull B hB ∧ IsEncodingOf θ R.2 U'.lat := by
  intro q T counts read basis S X R B
  let Y := Residue.preimage q U.lat.carrierModule S
  have decodeX : X.map read = Y.restrictScalars ℤ := writtenPeriodModification_map hp hz pres size x U hx M
  have fgY : Y.FG := U.lat.fg_of_le Residue.preimage_le
  have fgX : X.FG := (Submodule.fg_map_iff read (periodReadTableau_injective θ (Equiv.refl _))).1
    (decodeX.symm ▸ fgY.restrictScalars)
  let I := periodPrefixIdeal Y
  have nz (i : Fin δ) : I i ≠ 0 := periodModificationPrefixIdeal_ne_zero hp hz U S i
  let v (i : Fin δ) := read (periodPrefixVector T X i)
  have pb : IsPseudoBasis Y I v := periodPrefixVector_isPseudoBasis hz pres size decodeX fgX fgY nz
  have frame : B = (Matrix.of v)ᵀ := rfl
  have unit := (Matrix.linearIndependent_rows_iff_isUnit (A := Matrix.of v)).1 pb.indep
  have hB : Function.Injective B.mulVec := by
    rw [frame]
    exact Matrix.mulVec_injective_iff_isUnit.2 ((Matrix.isUnit_transpose _).2 unit)
  have oldGram : x.2.map θ.equivFun.symm = U.T := by
    apply Matrix.ext
    intro i j
    apply v₀.injective
    have e := (hx.2.2 v₀).symm.trans (U.over v₀)
    exact congrFun₂ e i j
  have pull : R.2.2.map θ.equivFun.symm = Bᵀ * U.T * B := by
    change (periodFieldMatMul T R.1ᵀ (periodFieldMatMul T x.2 R.1)).map θ.equivFun.symm = _
    dsimp only [T]
    rw [periodFieldMatMul_decode hz pres size, periodFieldMatMul_decode hz pres size,
      oldGram, Matrix.transpose_map, Matrix.mul_assoc]
  let H := (U.lat.modif q S).metric.pullBack B hB
  have gram : H.Over (R.2.2.map θ.equivFun.symm) := by
    rw [pull]
    exact U.over.pullBack B hB
  let U' : LatData F (Fin δ) := ⟨I,nz,R.2.2.map θ.equivFun.symm,gram.totPos⟩
  have canonical (i : Fin δ) :=
    periodCanonicalIdeal_spec hz pres (Matrix.of (periodPrefixIdealRows X i)) (nz i)
      (periodPrefixIdealRows_span θ decodeX fgX fgY i)
  refine ⟨hB,U',?_,?_,?_,U'.over⟩
  · refine HermitianLattice.ext ?_ (Metric.ext (funext fun w => (gram w).symm))
    change directSumOfIdeals I = preimageUnder B Y
    rw [frame, pb.preimageUnder_eq]
  · exact fun i => (canonical i).1
  · intro y
    change y ∈ directSumOfIdeals I ↔ _
    rw [mem_directSumOfIdeals]
    exact forall_congr' fun i => (SetLike.ext_iff.1 (canonical i).2 (y i)).symm

end PrimeFiltration.OneField
