import SubexponentialFiltration.PlaneCalls

namespace SubexponentialFiltration

open QL QL.P01 PrimeFiltration OneField Matrix Module NumberField
open scoped MatrixOrder

/-- Exact acceptance test for an integral form on the input carrier.
For a nonfree plane, test the pairings on the integral basis rows,
rather than testing entries on the ambient field coordinates. -/
def generalFormAccept {n : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (x : WrittenLattice n 2) (A X : ℚ) (H : WrittenPlaneForm n) : Prop :=
  (∀ i j k, (periodDotProduct T (periodParentRows x i)
    (fun u => periodDotProduct T (H u) (periodParentRows x j)) k).den = 1) ∧
  (periodTraceGram T (H-(1/3 : ℚ) • x.2)).PosSemidef ∧
  (periodTraceGram T ((A*X) • x.2-H)).PosSemidef

theorem generalFormAccept_iff {n : ℕ} {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    {θ : Basis (Fin n) ℚ F} {T : Fin n → Fin n → Fin n → ℚ}
    (hT : IsMultiplicationTable θ T) (B : Basis (Fin n) ℤ (𝓞 F)) (hB : ∀ i, (B i : F) = θ i)
    (x : WrittenLattice n 2) (U : LatData F (Fin 2)) (enc : IsEncodingOf θ x U.lat) (v₀ : Place F)
    (H : WrittenPlaneForm n) (A X : ℚ)
    (basisSpan : Submodule.span ℤ (Set.range fun i u => θ.equivFun.symm (periodParentRows x i u)) =
      U.lat.carrierModule.restrictScalars ℤ) :
    generalFormAccept T x A X H ↔
      let Φ := H.map θ.equivFun.symm
      U.lat.IsIntegralForm Φ ∧ TotLe (((1/3 : ℚ) : F) • U.T) Φ ∧
        TotLe Φ (((A*X : ℚ) : F) • U.T) := by
  let Φ := H.map θ.equivFun.symm
  let b := fun i u => θ.equivFun.symm (periodParentRows x i u)
  have gram := primePowerLatDataMetric_eq x U enc v₀
  have leTest (Q R : WrittenPlaneForm n) :
      (periodTraceGram T (R-Q)).PosSemidef ↔
        TotLe (Q.map θ.equivFun.symm) (R.map θ.equivFun.symm) := by
    refine (periodTraceGram_psd_of_table hT (R-Q)).trans ?_
    unfold TotLe
    apply forall_congr'
    intro v
    rw [Matrix.le_iff]
    have maps : ((R-Q).map θ.equivFun.symm).map v =
        (R.map θ.equivFun.symm).map v - (Q.map θ.equivFun.symm).map v := by
      ext i j
      simp only [Matrix.sub_apply, Matrix.map_apply, map_sub]
    rw [maps]
  have scale (c : ℚ) : (c • x.2).map θ.equivFun.symm = (c : F) • U.T := by
    rw [← gram]
    ext i j
    exact (map_smul θ.equivFun.symm c (x.2 i j)).trans (Rat.smul_def _ _)
  have dot (u v : Fin 2 → Fin n → ℚ) :
      θ.equivFun.symm (periodDotProduct T u v) =
        (fun j => θ.equivFun.symm (u j)) ⬝ᵥ (fun j => θ.equivFun.symm (v j)) := by
    simp only [periodDotProduct,dotProduct,map_sum,decode_periodProduct_of_table hT]
  have pair (i j : Fin (2*n)) :
      θ.equivFun.symm (periodDotProduct T (periodParentRows x i)
        (fun u => periodDotProduct T (H u) (periodParentRows x j))) =
        b i ⬝ᵥ Φ *ᵥ b j := by
    rw [dot]
    congr 1
    ext u
    exact dot _ _
  have algebra : (∀ i j, IsIntegral ℤ (b i ⬝ᵥ Φ *ᵥ b j)) ↔ U.lat.HasIntegralValues Φ := by
    constructor
    · intro ok y hy z hz
      have yl : y ∈ Submodule.span ℤ (Set.range b) := by rw [basisSpan]; exact hy
      have zl : z ∈ Submodule.span ℤ (Set.range b) := by rw [basisSpan]; exact hz
      clear hy hz
      induction yl using Submodule.span_induction with
      | zero => simpa using (isIntegral_zero : IsIntegral ℤ (0 : F))
      | add y w _ _ hy hw => simpa only [add_dotProduct] using hy.add hw
      | smul a y _ hy => simpa only [smul_dotProduct] using hy.zsmul a
      | mem y hy =>
        obtain ⟨i,rfl⟩ := hy
        induction zl using Submodule.span_induction with
        | zero => simpa using (isIntegral_zero : IsIntegral ℤ (0 : F))
        | add z w _ _ hz hw => simpa only [mulVec_add,dotProduct_add] using hz.add hw
        | smul a z _ hz => simpa only [mulVec_smul,dotProduct_smul] using hz.zsmul a
        | mem z hz => obtain ⟨j,rfl⟩ := hz; exact ok i j
    · intro int i j
      have mem (k : Fin (2*n)) : b k ∈ U.lat.carrierModule := by
        have z := Submodule.subset_span (R := ℤ) (Set.mem_range_self (f := b) k)
        rwa [basisSpan] at z
      exact int _ (mem i) _ (mem j)
  unfold generalFormAccept
  rw [leTest,leTest,scale,scale]
  constructor
  · rintro ⟨ints,lo,hi⟩
    have integral : U.lat.HasIntegralValues Φ := algebra.mp (fun i j => by
      rw [← pair]
      exact (primePowerCoordinateDenominators_eq_one B hB _).1 (ints i j))
    have pos : TotPos Φ := by
      intro v
      have lo' := (smul_totLe_iff.1 lo) v
      rw [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] at lo'
      exact ((U.pos v).smul (by norm_num : (0 : ℝ) < 1/3)).of_le lo'
    exact ⟨HermitianLattice.isIntegralForm_iff.2 ⟨pos,integral⟩,lo,hi⟩
  · rintro ⟨int,lo,hi⟩
    refine ⟨fun i j => (primePowerCoordinateDenominators_eq_one B hB _).2 ?_,lo,hi⟩
    rw [pair]
    exact algebra.mpr int.val i j

end SubexponentialFiltration
