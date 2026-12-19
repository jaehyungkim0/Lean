import PrimeFiltration.PeriodWrittenWeylLattice
import QL.P01.Major.SpecialShapes

namespace PrimeFiltration.OneField
open QL QL.P01 QL.Shape Matrix Module NumberField Submodule

private def writtenGramEntries {n d : ℕ} (x : WrittenLattice n d) :
    Matrix (Fin d × Fin d) (Fin n) ℚ :=
  Matrix.of fun ij a => x.2 ij.1 ij.2 a

private def writtenIdealDenominators {n d : ℕ} (x : WrittenLattice n d) : ℕ :=
  ∏ i : Fin d, (x.1 i).1

/-- Clear the source pseudo-basis denominators in both arguments and
the metric denominators once. -/
noncomputable def writtenIntegralMetricScale {n d : ℕ} (x : WrittenLattice n d) : ℕ :=
  writtenIdealDenominators x ^ 2 * (writtenGramEntries x).den

theorem writtenIntegralMetricScale_poly {Γ : Ctx} {n d : Γ.ι → ℕ} {x : ∀ i, WrittenLattice (n i) (d i)}
    (hn : PolyU Γ n) (hd : PolyU Γ d) (hx : Poly Γ x) :
    Poly Γ fun i => writtenIntegralMetricScale (x i) := by
  let ed := PolyEnum.fin hd
  have entries : Poly Γ fun i => writtenGramEntries (x i) := by
    apply Poly.lam (ed.prod ed)
    apply Poly.lam (PolyEnum.fin hn).weaken
    let Ω := (Γ.all fun i => Fin (d i) × Fin (d i)).all fun p => Fin (n p.1)
    have ij : Poly Ω fun p => p.1.2.1 := Poly.var.weaken
    have a : Poly Ω fun p => p.2.1 := Poly.var
    exact (((hx.snd.weaken.weaken.app ij.fst).app ij.snd).app a)
  have D : Poly Γ fun i => writtenIdealDenominators (x i) := by
    unfold writtenIdealDenominators
    exact Poly.finset_prod_nat (Poly.finset_univ ed) (hx.fst.weaken.app Poly.var).fst
  exact (D.nat_pow (Poly.un_const 2)).nat_mul entries.matrix_den

variable {p n d : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ F} {A : Fin n → Finset (ZMod p)}

private theorem isIntegral_decode_periodInts (hz : IsPrimitiveRoot ζ p)
    (pres : IsPeriodPresentation ζ F θ A) (w : Fin n → ℤ) :
    IsIntegral ℤ (θ.equivFun.symm fun a => (w a : ℚ)) := by
  apply (periodIntegralExpansion hz pres _).2
  refine ⟨w, ?_, ?_⟩
  · exact (θ.equivFun_symm_apply _).symm
  · intro z h
    have hz' := congrArg θ.equivFun h
    rw [LinearEquiv.apply_symm_apply] at hz'
    funext a
    exact_mod_cast (congrFun (θ.repr_sum_self (fun i => (z i : ℚ))) a).symm.trans (congrFun hz' a)

private theorem integralCoordinate (x : WrittenLattice n d) (U : LatData F (Fin d))
    (hx : IsEncodingOf θ x U.lat) {y : Fin d → F} (hy : y ∈ U.lat.carrierModule) (i : Fin d) :
    IsIntegral ℤ ((writtenIdealDenominators x : F) * y i) := by
  let D := writtenIdealDenominators x
  have divides : (x.1 i).1 ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  obtain ⟨c,hc⟩ := divides
  have mem := (hx.2.1 y).1 hy i
  change IsIntegral ℤ ((D : F) * y i)
  generalize y i = f at mem ⊢
  induction mem using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨j,rfl⟩ := hz
    have clear := (hx.1 i).2.1.2 j
    rw [hc, Nat.cast_mul, mul_comm ((x.1 i).1 : F), mul_assoc]
    exact (isIntegral_natCast c).mul clear
  | zero => simpa only [mul_zero] using (isIntegral_zero : IsIntegral ℤ (0 : F))
  | add a b _ _ ha hb => simpa only [mul_add] using ha.add hb
  | smul k a _ ha =>
    simpa only [zsmul_eq_mul, mul_left_comm (D : F)] using (isIntegral_intCast k).mul ha

set_option maxHeartbeats 1000000 in
/-- The written scale makes the original metric positive definite and
integral on the original pseudo-basis lattice. -/
theorem writtenIntegralMetricScale_spec [IsTotallyReal F] (hz : IsPrimitiveRoot ζ p)
    (pres : IsPeriodPresentation ζ F θ A)
    (x : WrittenLattice n d) (U : LatData F (Fin d)) (hx : IsEncodingOf θ x U.lat) (v₀ : Place F) :
    0 < writtenIntegralMetricScale x ∧ U.lat.IsIntegralForm ((writtenIntegralMetricScale x : F) • U.T) := by
  let D := writtenIdealDenominators x
  let R := writtenGramEntries x
  let b := writtenIntegralMetricScale x
  have dpos : 0 < D := Finset.prod_pos fun i _ => (hx.1 i).2.1.1
  have bpos : 0 < b := Nat.mul_pos (pow_pos dpos _) R.den_pos
  have H := writtenLatDataMetric_eq x U hx v₀
  have entries (i j : Fin d) : IsIntegral ℤ ((R.den : F) * U.T i j) := by
    have eq : (R.den : F) * U.T i j = θ.equivFun.symm (fun a => (R.num (i,j) a : ℚ)) := by
      rw [← Rat.cast_natCast, ← Rat.smul_def, ← H]
      change (R.den : ℚ) • θ.equivFun.symm (x.2 i j) = _
      rw [← map_smul]
      apply congrArg θ.equivFun.symm
      funext a
      exact (R.cast_num (i,j) a).symm
    exact eq ▸ isIntegral_decode_periodInts hz pres (R.num (i,j))
  have symm : ((b : F) • U.T).IsSymm := U.pos.isSymm.smul _
  refine ⟨bpos,⟨symm, ?_, ?_⟩⟩
  · intro y hy z hz'
    have eq : y ⬝ᵥ ((b : F) • U.T) *ᵥ z =
        ∑ i, ∑ j, ((D : F) * y i) * ((R.den : F) * U.T i j) * ((D : F) * z j) := by
      simp only [dotProduct, mulVec, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      change y i * (((D^2 * R.den : ℕ) : F) * U.T i j * z j) = _
      push_cast
      ring
    rw [eq]
    exact IsIntegral.sum _ fun i _ => IsIntegral.sum _ fun j _ =>
      ((integralCoordinate x U hx hy i).mul (entries i j)).mul (integralCoordinate x U hx hz' j)
  · intro v u _ hu
    have pos : ((((b : F) • U.T).map v)).PosDef := by
      have mapEq : (((b : F) • U.T).map v) = (b : ℝ) • U.T.map v := by ext i j; simp
      rw [mapEq]
      exact (U.pos v).smul (by exact_mod_cast bpos)
    exact pos.dotProduct_mulVec_pos hu

end PrimeFiltration.OneField
