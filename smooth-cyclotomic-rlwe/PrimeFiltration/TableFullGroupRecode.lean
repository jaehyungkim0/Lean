import PrimeFiltration.PeriodFullGroupRecode
import PrimeFiltration.TableModificationRecode

namespace PrimeFiltration

open QL QL.P01 Matrix Module NumberField OneField

/-- The same written prefix recoding applies to every full integer lattice
in field coordinates. The new metric is the actual pullback. -/
theorem tableFullGroupRecode_spec {n δ : ℕ} {F : Type} [Field F] [NumberField F]
    {θ : Basis (Fin n) ℚ F} {T : Fin n → Fin n → Fin n → ℚ} (hT : IsMultiplicationTable θ T)
    (basis : Basis (Fin n) ℤ (𝓞 F)) (same : ∀ i, (basis i : F) = θ i)
    (one : Fin n → ℚ) (unit_eq : θ.equivFun.symm one = 1)
    (M : HermitianLattice F (Fin δ)) [M.Full]
    (W : Matrix (Fin δ) (Fin δ) (Fin n → ℚ)) (hW : M.metric.Over (W.map θ.equivFun.symm))
    (X : Submodule ℤ (Fin δ → Fin n → ℚ))
    (decode : X.map (periodReadTableau θ (Equiv.refl (Fin δ))) = M.carrierModule.restrictScalars ℤ) :
    let R := tableModificationRecode T one W X
    let B := R.1.map θ.equivFun.symm
    ∃ (hB : Function.Injective B.mulVec) (U : LatData F (Fin δ)),
      U.lat = M.pull B hB ∧ IsEncodingOf θ R.2 U.lat := by
  intro R B
  let read := periodReadTableau θ (Equiv.refl (Fin δ))
  let Y := M.carrierModule
  have fgY : Y.FG := M.finitelyGenerated
  have fgX : X.FG := (Submodule.fg_map_iff read (periodReadTableau_injective θ (Equiv.refl _))).1
    (decode.symm ▸ fgY.restrictScalars)
  let I := periodPrefixIdeal Y
  have nz (i : Fin δ) : I i ≠ 0 := periodPrefixIdeal_ne_zero_of_span Y fgY (HermitianLattice.Full.span_eq) i
  let v (i : Fin δ) := read (tablePrefixVector T one X i)
  have pb : IsPseudoBasis Y I v := tablePrefixVector_isPseudoBasis hT basis same one unit_eq decode fgX fgY nz
  have frame : B = (Matrix.of v)ᵀ := rfl
  have unit := (Matrix.linearIndependent_rows_iff_isUnit (A := Matrix.of v)).1 pb.indep
  have hB : Function.Injective B.mulVec := by
    rw [frame]
    exact Matrix.mulVec_injective_iff_isUnit.2 ((Matrix.isUnit_transpose _).2 unit)
  have pull : R.2.2.map θ.equivFun.symm = Bᵀ * W.map θ.equivFun.symm * B := by
    change (periodFieldMatMul T R.1ᵀ (periodFieldMatMul T W R.1)).map θ.equivFun.symm = _
    rw [periodFieldMatMul_decode_of_table hT, periodFieldMatMul_decode_of_table hT,
      Matrix.transpose_map, Matrix.mul_assoc]
  have gram : (M.metric.pullBack B hB).Over (R.2.2.map θ.equivFun.symm) := by
    rw [pull]
    exact hW.pullBack B hB
  let U : LatData F (Fin δ) := ⟨I,nz,R.2.2.map θ.equivFun.symm,gram.totPos⟩
  have canonical (i : Fin δ) :=
    writtenCanonicalIdeal_spec_of_basis basis same (Matrix.of (periodPrefixIdealRows X i)) (nz i)
      (periodPrefixIdealRows_span θ decode fgX fgY i)
  refine ⟨hB,U,?_,?_,?_,U.over⟩
  · refine HermitianLattice.ext ?_ (Metric.ext (funext fun w => (gram w).symm))
    change directSumOfIdeals I = preimageUnder B Y
    rw [frame, pb.preimageUnder_eq]
  · exact fun i => (canonical i).1
  · intro y
    change y ∈ directSumOfIdeals I ↔ _
    rw [mem_directSumOfIdeals]
    exact forall_congr' fun i => (SetLike.ext_iff.1 (canonical i).2 (y i)).symm

end PrimeFiltration
