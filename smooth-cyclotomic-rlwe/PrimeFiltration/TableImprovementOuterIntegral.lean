import PrimeFiltration.PrimePowerIdealArithmetic
import PrimeFiltration.PeriodImprovementOuterIntegral

namespace PrimeFiltration

open QL QL.P01 Matrix Module NumberField Submodule OneField

variable {n r : ℕ} {E : Type} [Field E] [NumberField E] {θ : Basis (Fin n) ℚ E}

/-- A determinant supplies an integral coordinate-axis vector in the
fractional ideal written by a full integer basis. -/
theorem tableWrittenIdeal_natAbs_det_mem (B₀ : Basis (Fin n) ℤ (𝓞 E)) (hB₀ : ∀ j, (B₀ j : E) = θ j)
    (one : Fin n → ℚ) (hOne : θ.equivFun.symm one = 1) (x : WrittenLattice n r) (i : Fin r)
    (dpos : 0 < (x.1 i).1) :
    ((x.1 i).2.det.natAbs : E) ∈ span ℤ (Set.range (idealVector θ x i)) := by
  classical
  let M := (x.1 i).2
  let d := (x.1 i).1
  obtain ⟨a, coord⟩ := (writtenInteger_iff_of_basis B₀ hB₀ one).1
    (hOne.symm ▸ (show (1 : E) ∈ (1 : FractionalIdealOf E) from isIntegral_iff_mem_one.1 isIntegral_one))
  have unit : θ.equivFun.symm (fun j => (a j : ℚ)) = 1 := (congrArg θ.equivFun.symm (funext coord)).trans hOne
  let b := a ᵥ* M.adjugate
  have rows : b ᵥ* M = M.det • a := by
    dsimp only [b]
    rw [vecMul_vecMul, adjugate_mul, vecMul_smul, vecMul_one]
  have rep : (M.det : E) = ∑ j, ((d : ℤ) * b j) • idealVector θ x i j := by
    rw [← mul_one (M.det : E), ← unit]
    change (M.det : E) * θ.equivFun.symm (fun j => (a j : ℚ)) = _
    simp only [idealVector, ← Int.cast_smul_eq_zsmul ℚ, ← map_smul, ← map_sum]
    have lin : (M.det : E) • θ.equivFun.symm (fun j => (a j : ℚ)) =
        θ.equivFun.symm ((M.det : ℚ) • (fun j => (a j : ℚ))) := by
      simp [Algebra.smul_def, Finset.mul_sum, mul_assoc]
    change (M.det : E) • θ.equivFun.symm (fun j => (a j : ℚ)) = _
    rw [lin]
    congr 1
    funext k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    change (M.det : ℚ) * (a k : ℚ) = ∑ j, (((d : ℤ) * b j : ℤ) : ℚ) * ((M j k : ℚ) / d)
    have nonzero : (d : ℚ) ≠ 0 := by exact_mod_cast dpos.ne'
    have atK := congrFun rows k
    change (∑ j, b j * M j k) = M.det * a k at atK
    have ratK := congrArg (Int.cast : ℤ → ℚ) atK
    push_cast at ratK ⊢
    calc
      _ = ∑ j, (b j : ℚ) * (M j k : ℚ) := ratK.symm
      _ = _ := Finset.sum_congr rfl fun j _ => by field_simp
  have mem : (M.det : E) ∈ span ℤ (Set.range (idealVector θ x i)) := by
    rw [rep]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j))
  have sign := Submodule.smul_mem (span ℤ (Set.range (idealVector θ x i))) M.det.sign mem
  rwa [← Int.cast_smul_eq_zsmul E, smul_eq_mul, ← Int.cast_mul, Int.sign_mul_self_eq_natAbs, Int.cast_natCast] at sign

/-- A full fractional ideal forces the determinant of its written
square row matrix to be nonzero. -/
theorem tableWrittenIdeal_det_ne_zero (x : WrittenLattice n r) (i : Fin r)
    (I : FractionalIdealOf E) (hne : I ≠ 0)
    (basis : span ℤ (Set.range (idealVector θ x i)) =
      (I : Submodule (𝓞 E) E).restrictScalars ℤ) :
    (x.1 i).2.det ≠ 0 := by
  classical
  let U := span ℤ (Set.range (idealVector θ x i))
  have fg : U.FG := Submodule.fg_span (Set.finite_range _)
  have rank : finrank ℤ U = n := by
    rw [show U = _ from basis]
    change finrank ℤ I = n
    exact (fractionalIdeal_rank E (Units.mk0 I hne)).trans
      ((RingOfIntegers.rank E).trans (by simpa using Module.finrank_eq_card_basis θ))
  have ratrank : finrank ℚ (span ℚ (Set.range (idealVector θ x i))) = n := by
    have h := (finrank_linearSpan_rat fg).trans rank
    change finrank ℚ (span ℚ (U : Set E)) = n at h
    rwa [show span ℚ (U : Set E) = span ℚ (Set.range (idealVector θ x i)) from
      span_span_of_tower ℤ ℚ _] at h
  have indep := (linearIndependent_iff_card_eq_finrank_span (R := ℚ)).2
    ((Fintype.card_fin n).trans ratrank.symm)
  let M : Matrix (Fin n) (Fin n) ℚ := (x.1 i).2.map (Int.cast : ℤ → ℚ)
  let R : Matrix (Fin n) (Fin n) ℚ := ((x.1 i).1 : ℚ)⁻¹ • M
  have read : ∀ j, θ.equivFun (idealVector θ x i j) = R j := by
    intro j
    rw [idealVector, LinearEquiv.apply_symm_apply]
    funext k
    exact div_eq_inv_mul _ _
  have rowInd : LinearIndependent ℚ R := by
    have h := indep.map' θ.equivFun.toLinearMap (LinearEquiv.ker _)
    have eq : θ.equivFun.toLinearMap ∘ idealVector θ x i = R := funext read
    exact eq ▸ h
  have det : R.det ≠ 0 := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det R).1
    (Matrix.linearIndependent_rows_iff_isUnit.1 rowInd))
  intro zero
  apply det
  rw [show R = _ from rfl, det_smul, show M.det = ((x.1 i).2.det : ℚ) from
    ((Int.castRingHom ℚ).map_det (x.1 i).2).symm, zero, Int.cast_zero, mul_zero]

/-- Evaluating the integral bilinear form on two scaled coordinate axes
clears the denominators of the corresponding entry. -/
theorem tableWrittenIntegralForm_den_le {ι : Type} [Fintype ι] [DecidableEq ι]
    (B₀ : Basis (Fin n) ℤ (𝓞 E)) (hB₀ : ∀ j, (B₀ j : E) = θ j)
    (e : Fin r ≃ ι) (L : HermitianLattice E ι)
    (B : WrittenCovariance (n := n) (r := r)) (hB : L.IsIntegralForm (decodeTableauForm θ e B))
    (d : Fin r → ℕ) (positive : ∀ i, 0 < d i)
    (axes : ∀ i, Pi.single (e i) (d i : E) ∈ L.carrierModule)
    (i j : Fin r) (k : Fin n) : (B i j k).den ≤ d i * d j := by
  classical
  let F := decodeTableauForm θ e B
  have integ := hB.val _ (axes i) _ (axes j)
  have eval : (Pi.single (e i) (d i : E) ⬝ᵥ F *ᵥ Pi.single (e j) (d j : E)) =
      ((d i * d j : ℕ) : E) * θ.equivFun.symm (B i j) := by
    rw [single_dotProduct, mulVec_single]
    change (d i : E) * (F (e i) (e j) * d j) = _
    simp only [F, decodeTableauForm, Equiv.symm_apply_apply, Nat.cast_mul]
    ring
  change IsIntegral ℤ (Pi.single (e i) (d i : E) ⬝ᵥ F *ᵥ Pi.single (e j) (d j : E)) at integ
  rw [eval] at integ
  let m := d i * d j
  let v : Fin n → ℚ := (m : ℚ) • B i j
  have dec : θ.equivFun.symm v = (m : E)*θ.equivFun.symm (B i j) := by
    rw [show v = (m : ℚ) • B i j from rfl, map_smul, Algebra.smul_def, map_natCast]
  obtain ⟨ints, eq⟩ := (writtenInteger_iff_of_basis B₀ hB₀ v).1
    (isIntegral_iff_mem_one.1 (dec.symm ▸ integ))
  apply Rat.den_le_of_mul_eq (z := ints k) (Nat.mul_pos (positive i) (positive j))
  simpa only [v, Pi.smul_apply, smul_eq_mul] using (eq k).symm

end PrimeFiltration
