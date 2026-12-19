import PrimeFiltration.PeriodImprovementOuterIntegral
import PrimeFiltration.PeriodImprovementOuterStateSize

namespace PrimeFiltration.OneField

open QL QL.P01 QL.Shape QL.Square QL.Descent Matrix Module NumberField Submodule
open scoped MatrixOrder

/-- One denominator bound for the integral form on the written Weyl lattice. -/
noncomputable def writtenImprovementIntegralDenom {n r : ℕ} (x : WrittenLattice n r) : ℕ :=
  (∑ i, (x.1 i).2.det.natAbs)^2

theorem writtenImprovementIntegralDenom_poly {Γ : Ctx} {n r : Γ.ι → ℕ}
    {x : ∀ i, WrittenLattice (n i) (r i)} (hn : PolyU Γ n) (hr : PolyU Γ r)
    (hx : Poly Γ x) : Poly Γ fun i => writtenImprovementIntegralDenom (x i) := by
  have base : Poly Γ fun i => ∑ j, ((x i).1 j).2.det.natAbs := by
    apply (Poly.finset_univ (PolyEnum.fin hr)).finset_sum_nat
    let Δ := Γ.ext (fun i => Fin (r i)) fun _ j => j ∈ Finset.univ
    have A : Poly Δ fun q => (x q.1).1 q.2.1 |>.2 := (hx.fst.weaken.app Poly.var).snd
    have en : PolyEnum Δ (fun q => Fin (n q.1)) := PolyEnum.fin hn.weaken
    exact (Poly.det (Poly.const (1 : ℤ)) A).int_natAbs
  exact base.nat_pow (Poly.un_const 2)

variable {p n r δ g j : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {E : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ E} {A : Fin n → Finset (ZMod p)}
    [IsTotallyReal E] [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]

set_option maxHeartbeats 2000000 in
theorem writtenImprovementOuterLattice_bounds (hz : IsPrimitiveRoot ζ p)
    (pres : IsPeriodPresentation ζ E θ A) (size : ∀ i, (A i).card = finrank E K)
    (realField : ∀ w : E →+* ℂ, ∃ v : E →+* ℝ, w = Complex.ofRealHom.comp v)
    (x : WrittenLattice n δ) (U : LatData E (Fin δ)) (hx : IsEncodingOf θ x U.lat)
    (v₀ : Place E) (hg : g ∈ Set.Ioo 0 δ) (hj : 2 ≤ j) (e : Fin r ≃ SST ((2*j) • ω δ g))
    (c : WrittenNormalizedMajorant n r) (upper : ℚ) (le : c.2.2 ≤ upper)
    (good : (calculus U hg j).L.IsMajorized
      ⟨decodeTableauForm θ e c.1, decodeTableauForm θ e c.2.1, c.2.2⟩) :
    let table := periodMultiplicationTable p (fun a => (A a).image ZMod.val)
    let W := writtenWeylLattice table x ((2*j) • ω δ g) e
    let cap := (upper * r : ℚ) • W.2
    let bound := periodImprovementEntryBound table (Matrix.of (periodSharpRows p n (writeCells A))) cap
    (∀ i l k, (c.1 i l k).den ≤ writtenImprovementIntegralDenom W ∧ |c.1 i l k| ≤ bound) ∧
      (∀ i l k, |c.2.1 i l k| ≤ bound) := by
  classical
  intro table W cap bound
  let ν := (2*j) • ω δ g
  let L := (calculus U hg j).L
  let F (B : WrittenCovariance (n := n) (r := r)) := decodeTableauForm θ e B
  let D (a : Fin r) := (W.1 a).2.det.natAbs
  have δpos : 0 < δ := (Nat.zero_le g).trans_lt hg.2
  have coord (a : Fin r) : span ℤ (Set.range (idealVector θ W a)) =
        ((U.weyl ν).ideal (e a) : Submodule (𝓞 E) E).restrictScalars ℤ :=
    writtenWeightIdeal_eq hz pres size x U hx δpos (e a).1.wt
  have dpos (a : Fin r) : 0 < D a :=
    Int.natAbs_pos.2 (writtenIdeal_det_ne_zero W a _ ((U.weyl ν).ne (e a)) (coord a))
  have axes (a : Fin r) : Pi.single (e a) (D a : E) ∈ L.carrierModule := by
    let z : Fin r → E := Pi.single a (D a : E)
    have az : z ∘ e.symm = Pi.single (e a) (D a : E) := by
      ext k
      obtain ⟨i,rfl⟩ := e.surjective k
      by_cases ha : i = a
      · subst i; simp [z]
      · simp [z, ha]
    rw [← az]
    have hw := (writtenWeylLattice_spec hz pres size x U hx δpos v₀ ν e).1 z
    rw [HermitianLattice.mem_reindex] at hw
    apply hw.mpr
    intro i
    obtain rfl | ne := eq_or_ne i a
    · simpa only [z, Pi.single_eq_same] using writtenIdeal_natAbs_det_mem hz pres W i
        (show 0 < (W.1 i).1 from Matrix.den_pos _)
    · rw [show z i = 0 from Pi.single_eq_of_ne ne _]
      exact Submodule.zero_mem _
  have mt : F W.2 = L.T := by
    apply decodeTableauForm_of_matrix
    have eq := writtenWeylMetric_eq hz pres size x.2 ν e
    rw [writtenLatDataMetric_eq x U hx v₀] at eq
    exact eq
  have capEq : F cap = (((upper * Fintype.card (SST ν) : ℚ) : E) • L.T) := by
    rw [← mt, Fintype.card_congr e.symm, Fintype.card_fin]
    apply Matrix.ext
    intro a b
    change θ.equivFun.symm (((upper * r : ℚ) • W.2) (e.symm a) (e.symm b)) =
      ((upper * r : ℚ) : E) * θ.equivFun.symm (W.2 (e.symm a) (e.symm b))
    rw [Matrix.smul_apply, map_smul, Algebra.smul_def]
    rfl
  have readEq (B : WrittenCovariance (n := n) (r := r)) :
      B.map θ.equivFun.symm = (F B).submatrix e e := by
    ext a b
    simp only [F, decodeTableauForm, Matrix.map_apply, Matrix.submatrix_apply, e.symm_apply_apply]
  have mb := periodImprovementMajorized_absLe good (valid_calculus U hg j hj).orbits le
  have mag (B : WrittenCovariance (n := n) (r := r)) (h : AbsLe (F B) (F cap))
      (i l : Fin r) (k : Fin n) : |B i l k| ≤ bound := by
    apply periodImprovementEntryBound_le hz pres size B cap i l k
    apply (periodAbsLe_iff hz pres size realField B cap).2
    rw [readEq, readEq, periodAbsLe_submatrix_iff]
    exact h
  have allDen (i l : Fin r) (k : Fin n) : (c.1 i l k).den ≤ writtenImprovementIntegralDenom W := by
    refine (writtenIntegralForm_den_le hz pres e L.toHermitianLattice c.1 good.integral D dpos axes i l k).trans ?_
    have each (a : Fin r) : D a ≤ ∑ b, D b :=
      Finset.single_le_sum (fun b _ => Nat.zero_le (D b)) (Finset.mem_univ a)
    unfold writtenImprovementIntegralDenom
    rw [pow_two]
    exact Nat.mul_le_mul (each i) (each l)
  exact ⟨fun i l k => ⟨allDen i l k, mag c.1 (capEq ▸ mb.1) i l k⟩,
    mag c.2.1 (capEq ▸ mb.2)⟩

end PrimeFiltration.OneField
