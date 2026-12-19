import SubexponentialFiltration.GeneralFormCost
import SubexponentialFiltration.WrittenParentBasis
import PrimeFiltration.TableImprovementOuterBounds

namespace SubexponentialFiltration

open QL QL.P01 PrimeFiltration OneField Matrix Module NumberField
open scoped MatrixOrder

set_option maxHeartbeats 2100000 in
theorem generalForm_entries {n : ℕ} {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    {θ : Basis (Fin n) ℚ F} {T : Fin n → Fin n → Fin n → ℚ}
    (table : IsMultiplicationTable θ T) (one : Fin n → ℚ) (unit : θ.equivFun.symm one = 1)
    (B : Basis (Fin n) ℤ (𝓞 F)) (hB : ∀ j, (B j : F) = θ j)
    (x : WrittenLattice n 2) (U : LatData F (Fin 2)) (enc : IsEncodingOf θ x U.lat)
    (v₀ : Place F) (A X : ℚ) (H : WrittenPlaneForm n) (accepted : generalFormAccept T x A X H) :
    ∀ a b k, (H a b k).den ≤ writtenImprovementIntegralDenom x ∧
      |H a b k| ≤ tableImprovementEntryBound T one ((A*X) • x.2) := by
  classical
  let D (a : Fin 2) := (x.1 a).2.det.natAbs
  have coords (a : Fin 2) : Submodule.span ℤ (Set.range (idealVector θ x a)) =
      (U.ideal a : Submodule (𝓞 F) F).restrictScalars ℤ := by
    ext z
    have eq := enc.2.1 (Pi.single a z)
    change (Pi.single a z ∈ directSumOfIdeals U.ideal ↔ _) at eq
    rw [mem_directSumOfIdeals] at eq
    rw [Submodule.restrictScalars_mem]
    change _ ↔ z ∈ U.ideal a
    constructor
    · intro hz
      have rhs (b : Fin 2) : (Pi.single a z : Fin 2 → F) b ∈ Submodule.span ℤ (Set.range (idealVector θ x b)) := by
        obtain rfl | ne := eq_or_ne b a
        · simpa only [Pi.single_eq_same] using hz
        · rw [Pi.single_eq_of_ne ne]
          exact Submodule.zero_mem _
      simpa only [Pi.single_eq_same] using (eq.mpr rhs) a
    · intro hz
      have lhs (b : Fin 2) : (Pi.single a z : Fin 2 → F) b ∈ U.ideal b := by
        obtain rfl | ne := eq_or_ne b a
        · simpa only [Pi.single_eq_same] using hz
        · rw [Pi.single_eq_of_ne ne]
          exact Submodule.zero_mem _
      simpa only [Pi.single_eq_same] using (eq.mp lhs) a
  have pos a : 0 < D a := Int.natAbs_pos.2 (tableWrittenIdeal_det_ne_zero x a _ (U.ne a) (coords a))
  have axes (a : Fin 2) : Pi.single a (D a : F) ∈ U.lat.carrierModule := by
    apply (enc.2.1 _).mpr
    intro j
    obtain rfl | ne := eq_or_ne j a
    · simpa only [Pi.single_eq_same] using tableWrittenIdeal_natAbs_det_mem B hB one unit x j
        (Nat.zero_lt_of_lt (enc.1 j).2.1.1)
    · rw [Pi.single_eq_of_ne ne]
      exact Submodule.zero_mem _
  have ⟨int,_,hi⟩ := (generalFormAccept_iff table B hB x U enc v₀ H A X
    (writtenParentRows_span x enc)).mp accepted
  have mag : periodAbsLe T H ((A*X) • x.2) := by
    apply (primePowerAbsLe_of_table table H _).2
    have scale : ((A*X) • x.2).map θ.equivFun.symm = ((A*X : ℚ) : F) • U.T := by
      rw [← primePowerLatDataMetric_eq x U enc v₀]
      ext i j
      exact (map_smul θ.equivFun.symm (A*X) (x.2 i j)).trans (Rat.smul_def _ _)
    rw [scale]
    refine ⟨hi, fun v => ?_⟩
    rw [Matrix.map_neg _ (map_neg v)]
    have ps := (int.totPos v).posSemidef
    exact (neg_nonpos.mpr (Matrix.nonneg_iff_posSemidef.mpr ps)).trans
      ((Matrix.nonneg_iff_posSemidef.mpr ps).trans (hi v))
  have integrate : U.lat.IsIntegralForm (decodeTableauForm θ (Equiv.refl (Fin 2)) H) := int
  have each a : D a ≤ ∑ b, D b := Finset.single_le_sum (fun b _ => Nat.zero_le (D b)) (Finset.mem_univ a)
  intro a b k
  refine ⟨(tableWrittenIntegralForm_den_le B hB (Equiv.refl _) U.lat H integrate D pos axes a b k).trans ?_,
    tableImprovementEntryBound_le table one unit H _ a b k mag⟩
  unfold writtenImprovementIntegralDenom
  rw [pow_two]
  exact Nat.mul_le_mul (each a) (each b)

theorem generalForm_small {Γ : Ctx} {n : Γ.ι → ℕ}
    {F : Γ.ι → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)] [∀ i, IsTotallyReal (F i)]
    {θ : ∀ i, Basis (Fin (n i)) ℚ (F i)}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ} {one : ∀ i, Fin (n i) → ℚ}
    {x : ∀ i, WrittenLattice (n i) 2} {A X : Γ.ι → ℚ}
    (table : ∀ i, IsMultiplicationTable (θ i) (T i)) (unit : ∀ i, (θ i).equivFun.symm (one i) = 1)
    (B : ∀ i, Basis (Fin (n i)) ℤ (𝓞 (F i))) (hB : ∀ i j, (B i j : F i) = θ i j)
    (v₀ : ∀ i, Place (F i))
    (hn : PolyU Γ n) (hT : Poly Γ T) (ho : Poly Γ one) (hx : Poly Γ x)
    (hA : Poly Γ A) (hX : Poly Γ X) :
    Small Γ (fun i => WrittenPlaneForm (n i)) (fun i H =>
      generalFormAccept (T i) (x i) (A i) (X i) H ∧
        ∃ U : LatData (F i) (Fin 2), IsEncodingOf (θ i) (x i) U.lat) := by
  let two : PolyU Γ (fun _ => 2) := Poly.un_const 2
  let bound i := tableImprovementEntryBound (T i) (one i) ((A i*X i) • (x i).2)
  have hD := writtenImprovementIntegralDenom_poly hn two hx
  have mag : Poly Γ bound :=
    tableImprovementEntryBound_poly hn hT ho (periodRationalFormScale_poly hn two hx.snd (hA.rat_mul hX))
  refine (Small.finPi two.bd (Small.finPi two.bd (Small.finPi hn.bd
    (Small.rat hD.un_size.bd mag.leafCount)))).mono ?_
  rintro i H ⟨accepted,U,enc⟩ a b k
  obtain ⟨den,val⟩ := generalForm_entries (table i) (one i) (unit i) (B i) (hB i) (x i)
    U enc (v₀ i) (A i) (X i) H accepted a b k
  exact ⟨den.trans (Nat.lt_size_self _).le,
    val.trans ((le_abs_self (bound i)).trans (rat_abs_le_of_leafCount le_rfl))⟩

end SubexponentialFiltration
