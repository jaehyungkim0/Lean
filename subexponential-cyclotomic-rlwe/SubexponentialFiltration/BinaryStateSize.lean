import SubexponentialFiltration.BinaryNormalize
import PrimeFiltration.TableWeylScaleLower
import PrimeFiltration.TableWeylTidySize

namespace SubexponentialFiltration

open QL QL.P01 QL.Shape PrimeFiltration OneField Matrix Module NumberField

private theorem normalizeGrid_le {n r : ℕ} (p : ℕ) (T : Fin n → Fin n → Fin n → ℚ)
    (H : WrittenCovariance (n := n) (r := r)) {a b : ℚ}
    (τ : 0 < periodMetricLowerWithIdentity T (tableLatticeIdentity T) H) (ap : 0 < a) (le : a ≤ b) :
    tableNormalizeGrid p T H b ≤ tableNormalizeGrid p T H a := by
  unfold tableNormalizeGrid
  apply Nat.pow_le_pow_right (by decide)
  apply ceilLog_le_iff.2
  exact (div_le_div_of_nonneg_left (by positivity) (mul_pos ap τ)
    (mul_le_mul_of_nonneg_right le τ.le)).trans (le_two_pow_ceilLog _)

set_option maxHeartbeats 2500000 in
/-- Bound each component of the next stored row by data computed from
the original plane, the chosen shape, and the new scale. The bit length
of the previous row is not a parameter of the bound. -/
theorem binaryNormalize_entryBounds {n m : ℕ} {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    {θ : Basis (Fin n) ℚ F} {T : Fin n → Fin n → Fin n → ℚ}
    (hT : IsMultiplicationTable θ T) (one : Fin n → ℚ) (hOne : θ.equivFun.symm one = 1)
    (short : ∀ v : Place F, ∑ i, |v (θ i)| ≤ ((n*m : ℕ) : ℝ))
    (B : Basis (Fin n) ℤ (𝓞 F)) (hB : ∀ i, (B i : F) = θ i)
    (x : WrittenLattice n 2) (U : LatData F (Fin 2)) (hx : IsEncodingOf θ x U.lat) (v₀ : Place F)
    (ν : Shape 2) (target : ℚ) (raw : NormalizedRow n ν)
    (safe : 4*raw.2.2 ≤ target)
    (good : (U.weylN ν).IsMajorized (decodeWeylMajorant θ ⟨ν,raw⟩).2) :
    let e := Enumeration.equiv (SST ν)
    let W := tableWrittenWeylLattice T one x ν e
    let bound := tableImprovementEntryBound T one ((target*writtenShapeRank ν : ℚ) • W.2)
    let mesh := 3*tableNormalizeGrid (n*m) T W.2 (tableWeylScaleLower T one W)
    let out := binaryNormalize m T one x ν target raw
    (∀ i j k, (out.1 i j k).den ≤ writtenImprovementIntegralDenom W ∧ |out.1 i j k| ≤ bound) ∧
      (∀ i j k, (out.2.1 i j k).den ≤ mesh ∧ |out.2.1 i j k| ≤ bound) ∧ out.2.2 = target := by
  intro e W bound mesh out
  have cert := binaryNormalize_spec hT one hOne short x U hx v₀ ν target raw safe good
  have lower := tableWeylScaleLower_le hT one hOne B hB x U hx v₀ ν e raw good
  have entries := tableWeylMajorant_entries hT one hOne B hB x U hx v₀ ν e out target cert.2.le cert.1
  have pos : 0 < periodMetricLowerWithIdentity T (tableLatticeIdentity T) W.2 := by
    let places : Fin n ≃ Place F := Fintype.equivOfCardEq (by
      rw [Fintype.card_fin, card_place, finrank_eq_card_basis θ, Fintype.card_fin])
    have mt : W.2.map θ.equivFun.symm = ((U.weylN ν).T).submatrix e e := by
      unfold W tableWrittenWeylLattice
      rw [tableWrittenWeylMetric_eq hT one hOne,primePowerLatDataMetric_eq x U hx v₀]
      rfl
    have defn (v : Place F) : (evaluate θ v W.2).PosDef := by
      change ((W.2.map θ.equivFun.symm).map v).PosDef
      rw [mt]
      exact ((U.weylN ν).totPos v).submatrix e.injective
    exact (periodMetricLowerWithIdentity_spec hT places (tableLatticeIdentity T) W.2
      (tableLatticeIdentity_correct hT) defn).1
  have same : W.2 = tableWrittenWeylMetric T one x.2 ν e := rfl
  refine ⟨entries.1,fun i j k => ⟨?_,entries.2 i j k⟩,cert.2⟩
  have den := resetMetric_den_le (Q := tableNormalizeGrid (n*m) T W.2 raw.2.2)
    (by unfold tableNormalizeGrid; positivity) raw.2.2 raw.2.1 W.2 i j k
  exact den.trans (Nat.mul_le_mul_left 3
    (normalizeGrid_le (n*m) T W.2 pos (tableWeylScaleLower_pos T one W) lower))

set_option maxHeartbeats 3300000 in
theorem binaryNormalize_small {Γ : Ctx} {n m : Γ.ι → ℕ}
    {F : Γ.ι → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)] [∀ i, IsTotallyReal (F i)]
    {θ : ∀ i, Basis (Fin (n i)) ℚ (F i)}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ} {one : ∀ i, Fin (n i) → ℚ}
    {x : ∀ i, WrittenLattice (n i) 2} {U : ∀ i, LatData (F i) (Fin 2)}
    {ν : Γ.ι → Shape 2} {target : Γ.ι → ℚ}
    (hn : PolyU Γ n) (hm : Poly Γ m) (hT : Poly Γ T) (hone : Poly Γ one) (hx : Poly Γ x)
    (frame : Flags Γ ν) (ht : Poly Γ target)
    (table : ∀ i, IsMultiplicationTable (θ i) (T i)) (hOne : ∀ i, (θ i).equivFun.symm (one i) = 1)
    (short : ∀ i (v : Place (F i)), ∑ j, |v (θ i j)| ≤ ((n i*m i : ℕ) : ℝ))
    (B : ∀ i, Basis (Fin (n i)) ℤ (𝓞 (F i))) (hB : ∀ i j, (B i j : F i) = θ i j)
    (enc : ∀ i, IsEncodingOf (θ i) (x i) (U i).lat) (v₀ : ∀ i, Place (F i)) :
    Small Γ (fun i => NormalizedRow (n i) (ν i)) (fun i out =>
      ∃ raw : NormalizedRow (n i) (ν i), 4*raw.2.2 ≤ target i ∧
        ((U i).weylN (ν i)).IsMajorized (decodeWeylMajorant (θ i) ⟨ν i,raw⟩).2 ∧
        out = binaryNormalize (m i) (T i) (one i) (x i) (ν i) (target i) raw) := by
  let r i := writtenShapeRank (ν i)
  let e i := Enumeration.equiv (SST (ν i))
  let W i := tableWrittenWeylLattice (T i) (one i) (x i) (ν i) (e i)
  let D i := writtenImprovementIntegralDenom (W i)
  let G i := 3*tableNormalizeGrid (n i*m i) (T i) (W i).2 (tableWeylScaleLower (T i) (one i) (W i))
  let bound i := tableImprovementEntryBound (T i) (one i) ((target i*(r i : ℚ)) • (W i).2)
  have hr : PolyU Γ r := frame.enum.enumCard
  have hW : Poly Γ W := tableWrittenWeylLattice_poly hn (Poly.un_const 2) frame hT hone hx
  have hD : Poly Γ D := writtenImprovementIntegralDenom_poly hn hr hW
  have hG : Poly Γ G := (QL.Poly.const 3).nat_mul
    (tableNormalizeGrid_poly hn hr (hn.toPoly.nat_mul hm) hW.snd hT (tableWeylScaleLower_poly hn hr hT hone hW))
  have mag : Poly Γ bound :=
    tableImprovementEntryBound_poly hn hT hone
      (periodRationalFormScale_poly hn hr hW.snd (ht.rat_mul hr.toPoly.rat_natCast))
  have part {o : Γ.ι → ℕ} (h : Poly Γ o) :=
    Small.finPi hr.bd (Small.finPi hr.bd (Small.finPi hn.bd (Small.rat h.un_size.bd mag.leafCount)))
  refine ((part hD).prod ((part hG).prod ht.small)).mono ?_
  rintro i out ⟨raw,safe,good,rfl⟩
  obtain ⟨one,two,hscale⟩ := binaryNormalize_entryBounds (table i) (one i) (hOne i) (short i) (B i) (hB i)
    (x i) (U i) (enc i) (v₀ i) (ν i) (target i) raw safe good
  refine ⟨fun j k l => ⟨(one j k l).1.trans (Nat.lt_size_self _).le,?_⟩,
    (fun j k l => ⟨(two j k l).1.trans (Nat.lt_size_self _).le,?_⟩),hscale⟩
  · exact (one j k l).2.trans ((le_abs_self (bound i)).trans (rat_abs_le_of_leafCount le_rfl))
  · exact (two j k l).2.trans ((le_abs_self (bound i)).trans (rat_abs_le_of_leafCount le_rfl))

end SubexponentialFiltration
