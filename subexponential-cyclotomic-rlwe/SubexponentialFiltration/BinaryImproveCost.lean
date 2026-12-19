import SubexponentialFiltration.BinaryImprove
import SubexponentialFiltration.CalibratedAscentCost
import SubexponentialFiltration.CalibratedDescentCost
import SubexponentialFiltration.BinaryDeterminantCost

namespace SubexponentialFiltration

open QL QL.P01 QL.Shape QL.Square PrimeFiltration OneField Matrix Module NumberField

theorem determinantAmplitude_polyU {Γ : Ctx} {m n : Γ.ι → ℕ} (hm : PolyU Γ m) (hn : PolyU Γ n) :
    PolyU Γ fun i => determinantAmplitude (n i) (m i) :=
  (Poly.un_const (2^20)).un_mul ((hn.un_mul hm).un_succ.un_pow 4)

theorem gainRoot_poly {Γ : Ctx} {P A R : Γ.ι → ℕ}
    (hp : Poly Γ P) (ha : Poly Γ A) (hr : Poly Γ R) : Poly Γ fun i => gainRoot (P i) (A i) (R i) :=
  ((((QL.Poly.const (6400 : ℚ)).rat_mul (hp.rat_natCast.rat_pow (Poly.un_const 5))).rat_mul
    (ha.rat_natCast.rat_pow (Poly.un_const 2))).rat_div (hr.rat_natCast.rat_pow (Poly.un_const 2))).rootAbove
      (Poly.un_const 2) (QL.Poly.const 1)

theorem boundedGainRatio_poly {Γ : Ctx} {P A J j : Γ.ι → ℕ}
    (hp : Poly Γ P) (ha : Poly Γ A) (hJ : Poly Γ J) (hj : Poly Γ j) :
    Poly Γ fun i => boundedGainRatio (P i) (A i) (J i) (j i) :=
  Poly.ite' (hj.nat_le hJ)
    ((((QL.Poly.const (1600 : ℚ)).rat_mul (hp.rat_natCast.rat_pow (Poly.un_const 5))).rat_mul
      (ha.rat_natCast.rat_pow (Poly.un_const 2))).rat_div
        (binaryAspectMultiplier_poly ((QL.Poly.const 2).nat_mul hj)).rat_natCast) (QL.Poly.const 2)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5800000 in
theorem binaryImprove_feas {Γ : Ctx} {m n J A R c attempts : Γ.ι → ℕ}
    (cs power : ℕ) {room : Γ.ι → ℕ} (space : PBd Γ room) [∀ i, NeZero (m i)]
    {K : Γ.ι → Type} [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    [∀ i, IsCyclotomicExtension {m i} ℚ (K i)] {ζ : ∀ i, K i}
    {F : ∀ i, IntermediateField ℚ (K i)} [∀ i, IsTotallyReal (F i)]
    {θ : ∀ i, Basis (Fin (n i+1)) ℚ (F i)}
    {T : ∀ i, Fin (n i+1) → Fin (n i+1) → Fin (n i+1) → ℚ} {one : ∀ i, Fin (n i+1) → ℚ}
    (root : ∀ i, IsPrimitiveRoot (ζ i) (m i))
    (B : ∀ i, Basis (Fin (n i+1)) ℤ (𝓞 (F i))) (hB : ∀ i a, (B i a : F i) = θ i a)
    {D₀ : ∀ i, Matrix (Fin ((root i).powerBasis ℚ).dim) (Fin (n i+1)) ℚ}
    (cols : ∀ i a, (D₀ i).col a = ((root i).powerBasis ℚ).basis.equivFun ((B i a : F i) : K i))
    (short : ∀ i (v : Place (F i)) a, |v (B i a : F i)| ≤ m i)
    (table : ∀ i, IsMultiplicationTable (θ i) (T i)) (unit : ∀ i, (θ i).equivFun.symm (one i) = 1)
    (U : ∀ i, LatData (F i) (Fin 2)) {x : ∀ i, WrittenLattice (n i+1) 2}
    (enc : ∀ i, IsEncodingOf (θ i) (x i) (U i).lat) (v₀ : ∀ i, Place (F i))
    (hJpos : ∀ i, 1 ≤ J i) (hRpos : ∀ i, 1 ≤ R i) (dim : ∀ i, (R i)^4 = 2*J i)
    (large : ∀ i, (R i)^4 ≤ A i) (dyadic : ∀ i, IsPow2 (A i : ℚ)) (degree : ∀ i, (U i).lat.deg ≤ 0)
    {X : Γ.ι → ℚ} (hX : ∀ i, 1 ≤ X i) {seed : ∀ i, StoredRow (n i+1) 1}
    (seedGood : ∀ i, ((U i).weylN (1 • ω 2 1)).IsMajorized (decodeWeylMajorant (θ i) ⟨_,seed i⟩).2)
    (seedCap : ∀ i, (seed i).2.2 ≤ 2*A i*X i)
    (hm : PolyU Γ m) (hn : PolyU Γ n) (hJ : PolyU Γ J) (hc : PolyU Γ c) (ht : PolyU Γ attempts)
    (hN : PolyU Γ fun i => ((root i).powerBasis ℚ).dim)
    (hD₀ : Poly Γ D₀) (hT : Poly Γ T) (ho : Poly Γ one) (hx : Poly Γ x) (hseed : Poly Γ seed)
    (hAp : Poly Γ A) (hRp : Poly Γ R) (hXp : Poly Γ X) :
    Feas Γ (fun i => (baseAns cs).add (sizedPlaneAnswers (n i+1) power (room i))) fun i =>
      binaryImprove (m i) (J i) (A i) (R i) (c i) (attempts i) (D₀ i) (T i) (one i) (x i)
        (X i) (seed i) := by
  let ans (i : Γ.ι) := (baseAns cs).add (sizedPlaneAnswers (n i+1) power (room i))
  let b i := determinantAmplitude (n i+1) (m i)
  let P i := stageCalibration (m i) (n i+1) (J i) (b i)
  let r i := boundedGainRatio (P i) (A i) (J i)
  let Z i := gainRoot (P i) (A i) (R i)
  let det i := binaryDetTable (m i) (2*J i) (attempts i) (T i) (one i) (x i)
  let up (i : Γ.ι) (w : BinaryDets (n i+1)) :=
    ascendingTable (m i) (J i) (A i) (P i) (attempts i) (stageQuadricCalibration (m i) (n i+1))
      (D₀ i) (T i) (one i) (x i) (X i) (stageChildCutoff (m i) (n i+1)) (r i)
      (binaryInitialRows (T i) (one i) (seed i)) (binaryDetRead w)
  let Δ := Γ.ext (fun i => BinaryDets (n i+1)) (fun i w => (det i).inl.Out (ans i) (some w))
  have bpos (i : Γ.ι) : 0 < b i := by dsimp [b,determinantAmplitude]; positivity
  have aMax (i : Γ.ι) : max (J i) 1 ≤ A i := by
    have := dim i
    have := large i
    exact max_le (by omega) (by have := hJpos i; omega)
  have aOne (i : Γ.ι) : 1 ≤ A i := (le_max_right _ _).trans (aMax i)
  have pOne (i : Γ.ι) : 1 ≤ P i :=
    (by decide : 1 ≤ 2).trans (stageCalibration_bounds (b := b i) (NeZero.pos (m i)) (Nat.succ_pos _)
      (hJpos i) le_rfl).1
  have rates (i : Γ.ι) (j : ℕ) (hj : 2 ≤ j) : 1+1/(200*((n i+1 : ℕ) : ℝ)) ≤ (r i j : ℝ) := by
    have ν : (1 : ℝ) ≤ (n i+1 : ℕ) := by exact_mod_cast Nat.succ_pos (n i)
    have q : 1/(200*((n i+1 : ℕ) : ℝ)) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    exact (by linarith : 1+1/(200*((n i+1 : ℕ) : ℝ)) ≤ 2).trans
      (boundedGainRatio_ge_two (pOne i) (aMax i) hj)
  have data (i : Δ.ι) (k : ℕ) (hk : k ≤ 2*J i.1) :
      let f := (decodeWeylMajorant (θ i.1) ⟨k • ω 2 2,binaryDetRead i.2.1 k⟩).2
      ((U i.1).weylN (k • ω 2 2)).IsMajorized f ∧ (f.s : ℝ) ≤ (b i.1 : ℝ)^2 := by
    have spec := binaryDetTable_spec (J := 2*J i.1) (attempts := attempts i.1) (root i.1) (B i.1)
      (hB i.1) (table i.1) (one i.1) (unit i.1) (U i.1) (x i.1) (enc i.1) (v₀ i.1)
      (baseAns cs)
    obtain ⟨good, cap⟩ := spec.1 _ (Alg.out_inl.mp i.2.2) i.2.1 rfl k hk
    have nonpos : (k : ℝ)*(U i.1).lat.deg ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (degree i.1)
    refine ⟨good,determinantAmplitude_scale (Nat.succ_pos _) (NeZero.pos _) good.s_pos ?_⟩
    change Real.log (((decodeWeylMajorant (θ i.1) ⟨k • ω 2 2,binaryDetRead i.2.1 k⟩).2.s : ℚ) : ℝ) ≤ _ at cap
    linarith only [cap,nonpos]
  have grow (i : Γ.ι) (j : ℕ) (hj : 2 ≤ j) :
      ((2*j : ℕ) : ℝ) ≤ binarySchedule (A i) (r i) (j-1) :=
    boundedGainSchedule_grow (pOne i) (aMax i) hj
  have advance (i : Γ.ι) (j : ℕ) (hj : 2 ≤ j) (hi : j ≤ J i) :
      800*(P i : ℝ)^5*(A i : ℝ)^2*(binarySchedule (A i) (r i) (j-1) : ℝ)/√(2*(j : ℝ)) ≤
        binarySchedule (A i) (r i) j :=
    boundedGainSchedule_advance (Nat.succ_le_iff.mp (aOne i)) (pOne i) hj hi
  have bpoly := determinantAmplitude_polyU hm hn.un_succ
  have hP := stageCalibration_polyU hm hn.un_succ hJ.toPoly bpoly
  have hZ := gainRoot_poly hP.toPoly hAp hRp
  have init : Feas Γ (fun _ => baseAns cs) det :=
    binaryDetTable_feas cs root B hB (fun i v a => hB i a ▸ short i v a) table unit v₀ enc hm hn hx hT ho
      ((Poly.un_const 2).un_mul hJ) ht
  have ascend : Feas Δ (fun i => ans i.1) (fun i => up i.1 i.2.1) :=
    calibratedAscendingTable_feas (Γ := Δ) cs power space.weaken (fun i => root i.1) (fun i => B i.1)
      (fun i => hB i.1) (fun i => cols i.1) (fun i => short i.1) (fun i => table i.1)
      (fun i => unit i.1) (fun i => U i.1) (fun i => enc i.1) (fun i => v₀ i.1)
      (fun i => aOne i.1) (fun i => dyadic i.1) (fun i => bpos i.1) (fun i => hX i.1)
      (fun i => rates i.1) (fun i j lo _ => grow i.1 j lo) (fun i => advance i.1)
      (fun i => seedGood i.1) (fun i => seedCap i.1) (fun i k hk => (data i k hk).1)
      (fun i k hk => (data i k hk).2) hm.weaken hn.un_succ.weaken hJ.weaken bpoly.weaken ht.weaken
      hN.weaken hD₀.weaken hT.weaken ho.weaken hx.weaken hseed.weaken Poly.var hAp.weaken hXp.weaken
      (boundedGainRatio_poly hP.toPoly.weaken.weaken hAp.weaken.weaken hJ.toPoly.weaken.weaken Poly.var)
  have upSure (i : Δ.ι) :=
    (calibratedAscendingTable (attempts := attempts i.1) (root i.1) (B i.1) (hB i.1) (D₀ i.1)
      (cols i.1) (short i.1) (table i.1) (one i.1) (unit i.1) (U i.1) (x i.1) (enc i.1)
      (v₀ i.1) (hJpos i.1) (aOne i.1) (dyadic i.1) (bpos i.1) (hX i.1) (r i.1) (rates i.1)
      (fun j hj _ => grow i.1 j hj) (advance i.1) (seed i.1) (seedGood i.1) (seedCap i.1)
      (binaryDetRead i.2.1) (fun k hk => (data i k hk).1) (fun k hk => (data i k hk).2)
      (fun _ => ∅) (ε := 0) (by simp) (ans i.1)).1
  let Ω := Δ.ext (fun i => BinaryRows (n i.1+1)) (fun i a => (up i.1 i.2.1).Out (ans i.1) (some a))
  have z (i : Γ.ι) := gainRoot_spec (pOne i) (hRpos i) (dim i) (large i)
  have shortSum (i : Γ.ι) (v : Place (F i)) : ∑ a, |v (θ i a)| ≤ (((n i+1)*m i : ℕ) : ℝ) := calc
    _ ≤ ∑ _a : Fin (n i+1), (m i : ℝ) := Finset.sum_le_sum (fun a _ => hB i a ▸ short i v a)
    _ = _ := by simp
  unfold binaryImprove
  refine (Feas.inl (ans := ans) init).andThen (ascend.andThen ?_)
  apply Feas.inl
  exact completeBinaryDescent_feas (Γ := Ω) (X := fun i => X i.1.1)
    (S := fun i => binarySchedule (A i.1.1) (r i.1.1)) cs
    (fun i => root i.1.1) (fun i => table i.1.1) (fun i => unit i.1.1) (fun i => shortSum i.1.1)
    (fun i => B i.1.1) (fun i => hB i.1.1) (fun i => enc i.1.1) (fun i => v₀ i.1.1)
    (fun i => hJpos i.1.1) (fun i => one_le_mul_of_one_le_of_one_le (hX i.1.1) (z i.1.1).1)
    (fun i => upSure i.1 _ i.2.2 _ rfl)
    (fun i _ hl _ hk ha => gainDescent_oldCap (Nat.succ_le_iff.mp (aOne i.1.1)) (pOne i.1.1)
      (Nat.succ_le_iff.mp (hJpos i.1.1)) hk hl (hX i.1.1) (z i.1.1).1 (z i.1.1).2.1 (z i.1.1).2.2.1 ha)
    (fun i k hk => (data i.1 k (by omega)).1)
    hn.un_succ.weaken.weaken hm.toPoly.weaken.weaken hT.weaken.weaken ho.weaken.weaken hx.weaken.weaken
    hJ.weaken.weaken Poly.var ht.weaken.weaken Poly.var.weaken hP.toPoly.weaken.weaken hc.weaken.weaken
    (hXp.rat_mul hZ).weaken.weaken

end SubexponentialFiltration
