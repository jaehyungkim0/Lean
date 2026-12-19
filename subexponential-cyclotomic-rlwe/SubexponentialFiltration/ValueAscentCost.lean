import SubexponentialFiltration.ValueAscent
import SubexponentialFiltration.BinaryImproveCost

namespace SubexponentialFiltration

open QL QL.P01 QL.Shape QL.Square PrimeFiltration OneField Matrix Module NumberField

theorem valueRatio_poly {Γ : Ctx} {P A n j₀ j : Γ.ι → ℕ}
    (hp : Poly Γ P) (ha : Poly Γ A) (hn : Poly Γ n) (h₀ : Poly Γ j₀) (hj : Poly Γ j) :
    Poly Γ fun i => valueRatio (P i) (A i) (n i) (j₀ i) (j i) :=
  Poly.ite' (hj.nat_le h₀)
    (((QL.Poly.const (1600 : ℚ)).rat_mul (hp.rat_natCast.rat_pow (Poly.un_const 5))).rat_mul
      (ha.rat_natCast.rat_pow (Poly.un_const 2)))
    ((QL.Poly.const (1 : ℚ)).rat_add ((QL.Poly.const (1 : ℚ)).rat_div
      ((QL.Poly.const (200 : ℚ)).rat_mul hn.rat_natCast)))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5800000 in
theorem valueAscent_feas {Γ : Ctx} {m n J A j₀ : Γ.ι → ℕ}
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
    (hJpos : ∀ i, 1 ≤ J i) (hA : ∀ i, 1 ≤ A i) (dyadic : ∀ i, IsPow2 (A i : ℚ))
    (degree : ∀ i, (U i).lat.deg ≤ 0)
    (large : ∀ i, 800*(stageCalibration (m i) (n i+1) (J i) (determinantAmplitude (n i+1) (m i)) : ℝ)^5*
      (A i : ℝ)^2 ≤ √(2*(j₀ i : ℝ)))
    {X : Γ.ι → ℚ} (hX : ∀ i, 1 ≤ X i) {seed : ∀ i, StoredRow (n i+1) 1}
    (seedGood : ∀ i, ((U i).weylN (1 • ω 2 1)).IsMajorized (decodeWeylMajorant (θ i) ⟨_,seed i⟩).2)
    (grow : ∀ i j, 2 ≤ j → j ≤ J i →
      ((2*j : ℕ) : ℝ) ≤ binarySchedule (A i)
        (valueRatio (stageCalibration (m i) (n i+1) (J i) (determinantAmplitude (n i+1) (m i)))
          (A i) (n i+1) (j₀ i)) (j-1))
    (seedCap : ∀ i, (seed i).2.2 ≤ 2*A i*X i)
    (hm : PolyU Γ m) (hn : PolyU Γ n) (hJ : PolyU Γ J) (h₀ : Poly Γ j₀)
    (hN : PolyU Γ fun i => ((root i).powerBasis ℚ).dim)
    (hD₀ : Poly Γ D₀) (hT : Poly Γ T) (ho : Poly Γ one) (hx : Poly Γ x) (hseed : Poly Γ seed)
    (hAp : Poly Γ A) (hXp : Poly Γ X) :
    Feas Γ (fun i => (baseAns cs).add (sizedPlaneAnswers (n i+1) power (room i))) fun i =>
      valueAscent (m i) (J i) (A i) (j₀ i) (D₀ i) (T i) (one i) (x i)
        (X i) (seed i) := by
  let ans (i : Γ.ι) := (baseAns cs).add (sizedPlaneAnswers (n i+1) power (room i))
  let b i := determinantAmplitude (n i+1) (m i)
  let P i := stageCalibration (m i) (n i+1) (J i) (b i)
  let r i := valueRatio (P i) (A i) (n i+1) (j₀ i)
  let attempts i := binaryAttempts (J i)
  have ht : PolyU Γ attempts := (Poly.un_const 64).un_mul hJ.un_succ
  let det i := binaryDetTable (m i) (2*J i) (attempts i) (T i) (one i) (x i)
  let up (i : Γ.ι) (w : BinaryDets (n i+1)) :=
    ascendingTable (m i) (J i) (A i) (P i) (attempts i) (stageQuadricCalibration (m i) (n i+1))
      (D₀ i) (T i) (one i) (x i) (X i) (stageChildCutoff (m i) (n i+1)) (r i)
      (binaryInitialRows (T i) (one i) (seed i)) (binaryDetRead w)
  let Δ := Γ.ext (fun i => BinaryDets (n i+1)) (fun i w => (det i).inl.Out (ans i) (some w))
  have bpos (i : Γ.ι) : 0 < b i := by dsimp [b,determinantAmplitude]; positivity
  have pOne (i : Γ.ι) : 1 ≤ P i :=
    (by decide : 1 ≤ 2).trans (stageCalibration_bounds (b := b i) (NeZero.pos (m i)) (Nat.succ_pos _)
      (hJpos i) le_rfl).1
  have rates (i : Γ.ι) (j : ℕ) (hj : 2 ≤ j) : 1+1/(200*((n i+1 : ℕ) : ℝ)) ≤ (r i j : ℝ) := by
    have ν : (1 : ℝ) ≤ (n i+1 : ℕ) := by exact_mod_cast Nat.succ_pos (n i)
    have q : 1/(200*((n i+1 : ℕ) : ℝ)) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    unfold r valueRatio
    split
    · push_cast
      have pp : (1 : ℝ) ≤ (P i : ℝ)^5 := one_le_pow₀ (by exact_mod_cast pOne i)
      have aa : (1 : ℝ) ≤ (A i : ℝ)^2 := one_le_pow₀ (by exact_mod_cast hA i)
      have lo := one_le_mul_of_one_le_of_one_le pp aa
      rw [Nat.cast_add,Nat.cast_one] at q
      nlinarith only [q,lo]
    · push_cast
      rfl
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
  have advance (i : Γ.ι) (j : ℕ) (hj : 2 ≤ j) (_ : j ≤ J i) :
      800*(P i : ℝ)^5*(A i : ℝ)^2*(binarySchedule (A i) (r i) (j-1) : ℝ)/√(2*(j : ℝ)) ≤
        binarySchedule (A i) (r i) j := by
    have pos := binarySchedule_pos (Nat.succ_le_iff.mp (hA i)) (r := r i) (fun k hk =>
      Rat.cast_pos.mp ((by positivity : 0 < 1+1/(200*((n i+1 : ℕ) : ℝ))).trans_le (rates i k hk))) (j-1)
    have step := valueRatio_step (n := n i+1) (j := j) (by omega) (large i)
    obtain ⟨t,rfl⟩ : ∃ t, j = t+2 := ⟨j-2,by omega⟩
    change _ ≤ ((r i (t+2)*binarySchedule (A i) (r i) (t+1) : ℚ) : ℝ)
    rw [Rat.cast_mul,mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right step (Rat.cast_nonneg.mpr pos.le)
  have bpoly := determinantAmplitude_polyU hm hn.un_succ
  have hP := stageCalibration_polyU hm hn.un_succ hJ.toPoly bpoly
  have init : Feas Γ (fun _ => baseAns cs) det :=
    binaryDetTable_feas cs root B hB (fun i v a => hB i a ▸ short i v a) table unit v₀ enc hm hn hx hT ho
      ((Poly.un_const 2).un_mul hJ) ht
  have ascend : Feas Δ (fun i => ans i.1) (fun i => up i.1 i.2.1) :=
    calibratedAscendingTable_feas (Γ := Δ) cs power space.weaken (fun i => root i.1) (fun i => B i.1)
      (fun i => hB i.1) (fun i => cols i.1) (fun i => short i.1) (fun i => table i.1)
      (fun i => unit i.1) (fun i => U i.1) (fun i => enc i.1) (fun i => v₀ i.1)
      (fun i => hA i.1) (fun i => dyadic i.1) (fun i => bpos i.1) (fun i => hX i.1)
      (fun i => rates i.1) (fun i => grow i.1) (fun i => advance i.1)
      (fun i => seedGood i.1) (fun i => seedCap i.1) (fun i k hk => (data i k hk).1)
      (fun i k hk => (data i k hk).2) hm.weaken hn.un_succ.weaken hJ.weaken bpoly.weaken ht.weaken
      hN.weaken hD₀.weaken hT.weaken ho.weaken hx.weaken hseed.weaken Poly.var hAp.weaken hXp.weaken
      (valueRatio_poly hP.toPoly.weaken.weaken hAp.weaken.weaken hn.un_succ.toPoly.weaken.weaken h₀.weaken.weaken Poly.var)
  unfold valueAscent
  exact (Feas.inl (ans := ans) init).andThen ascend

end SubexponentialFiltration
