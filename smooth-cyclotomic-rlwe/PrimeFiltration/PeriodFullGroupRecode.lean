import PrimeFiltration.PeriodModificationRecode

namespace PrimeFiltration.OneField

open QL QL.P01 Matrix Module NumberField

theorem periodPrefixIdeal_ne_zero_of_span {F : Type} [Field F] [NumberField F] {δ : ℕ} (Y : Submodule (𝓞 F) (Fin δ → F)) (fg : Y.FG)
    (full : Submodule.span F (Y : Set (Fin δ → F)) = ⊤) (i : Fin δ) :
    periodPrefixIdeal Y i ≠ 0 := by
  classical
  have hx : Pi.single i (1 : F) ∈ Submodule.span F (Y : Set (Fin δ → F)) :=
    full ▸ Submodule.mem_top
  obtain ⟨m, mne, hm⟩ := exists_nsmul_mem hx
  have mem : (m : F) • Pi.single i (1 : F) ∈ periodPrefix Y (i.val+1) := by
    refine periodPrefix_mem.2 ⟨hm, fun j hj => ?_⟩
    have ne : j ≠ i := fun e => by subst j; omega
    simp [Pi.smul_apply, Pi.single_eq_of_ne ne]
  have zi : (m : F) ∈ (periodPrefixIdeal Y i : Submodule (𝓞 F) F) := by
    rw [periodPrefixIdeal_eq fg]
    refine ⟨_, mem, ?_⟩
    simp [Pi.smul_apply]
  intro zero
  rw [zero, FractionalIdeal.coe_zero, Submodule.mem_bot] at zi
  exact (Nat.cast_ne_zero.2 mne) zi

variable {p n δ : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ F} {A : Fin n → Finset (ZMod p)}

/-- The same written prefix recoding applies to every full integer lattice
in field coordinates. The new metric is the actual pullback. -/
theorem periodFullGroupRecode_spec (hz : IsPrimitiveRoot ζ p)
    (pres : IsPeriodPresentation ζ F θ A) (size : ∀ i, (A i).card = finrank F K)
    (M : HermitianLattice F (Fin δ)) [M.Full]
    (W : Matrix (Fin δ) (Fin δ) (Fin n → ℚ)) (hW : M.metric.Over (W.map θ.equivFun.symm))
    (X : Submodule ℤ (Fin δ → Fin n → ℚ))
    (decode : X.map (periodReadTableau θ (Equiv.refl (Fin δ))) = M.carrierModule.restrictScalars ℤ) :
    let T := periodMultiplicationTable p (fun a => (A a).image ZMod.val)
    let R := periodModificationRecode T W X
    let B := R.1.map θ.equivFun.symm
    ∃ (hB : Function.Injective B.mulVec) (U : LatData F (Fin δ)),
      U.lat = M.pull B hB ∧ IsEncodingOf θ R.2 U.lat := by
  intro T R B
  let read := periodReadTableau θ (Equiv.refl (Fin δ))
  let Y := M.carrierModule
  have fgY : Y.FG := M.finitelyGenerated
  have fgX : X.FG := (Submodule.fg_map_iff read (periodReadTableau_injective θ (Equiv.refl _))).1
    (decode.symm ▸ fgY.restrictScalars)
  let I := periodPrefixIdeal Y
  have nz (i : Fin δ) : I i ≠ 0 := periodPrefixIdeal_ne_zero_of_span Y fgY (HermitianLattice.Full.span_eq) i
  let v (i : Fin δ) := read (periodPrefixVector T X i)
  have pb : IsPseudoBasis Y I v := periodPrefixVector_isPseudoBasis hz pres size decode fgX fgY nz
  have frame : B = (Matrix.of v)ᵀ := rfl
  have unit := (Matrix.linearIndependent_rows_iff_isUnit (A := Matrix.of v)).1 pb.indep
  have hB : Function.Injective B.mulVec := by
    rw [frame]
    exact Matrix.mulVec_injective_iff_isUnit.2 ((Matrix.isUnit_transpose _).2 unit)
  have pull : R.2.2.map θ.equivFun.symm = Bᵀ * W.map θ.equivFun.symm * B := by
    change (periodFieldMatMul T R.1ᵀ (periodFieldMatMul T W R.1)).map θ.equivFun.symm = _
    dsimp only [T]
    rw [periodFieldMatMul_decode hz pres size, periodFieldMatMul_decode hz pres size,
      Matrix.transpose_map, Matrix.mul_assoc]
  have gram : (M.metric.pullBack B hB).Over (R.2.2.map θ.equivFun.symm) := by
    rw [pull]
    exact hW.pullBack B hB
  let U : LatData F (Fin δ) := ⟨I,nz,R.2.2.map θ.equivFun.symm,gram.totPos⟩
  have canonical (i : Fin δ) :=
    periodCanonicalIdeal_spec hz pres (Matrix.of (periodPrefixIdealRows X i)) (nz i)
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

end PrimeFiltration.OneField
