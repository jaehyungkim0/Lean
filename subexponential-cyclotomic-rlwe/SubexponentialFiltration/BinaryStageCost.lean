import SubexponentialFiltration.BinaryAscentCost
import SubexponentialFiltration.BinaryStageBudget
import SubexponentialFiltration.BinaryScaleCost

namespace SubexponentialFiltration

open QL QL.P01 QL.Shape QL.Square QL.Descent PrimeFiltration OneField Matrix Module NumberField

set_option maxHeartbeats 4800000 in
theorem binaryStage_resources {Γ : Ctx} {m n j D Θ A P : Γ.ι → ℕ}
    (cs power : ℕ) {room : Γ.ι → ℕ} (space : PBd Γ room) [∀ i, NeZero (m i)]
    {K : Γ.ι → Type} [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    [∀ i, IsCyclotomicExtension {m i} ℚ (K i)] {ζ : ∀ i, K i}
    {F : ∀ i, IntermediateField ℚ (K i)} [∀ i, IsTotallyReal (F i)]
    {θ : ∀ i, Basis (Fin (n i)) ℚ (F i)} {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    (root : ∀ i, IsPrimitiveRoot (ζ i) (m i))
    (B : ∀ i, Basis (Fin (n i)) ℤ (𝓞 (F i))) (hB : ∀ i a, (B i a : F i) = θ i a)
    {D₀ : ∀ i, Matrix (Fin ((root i).powerBasis ℚ).dim) (Fin (n i)) ℚ}
    (cols : ∀ i a, (D₀ i).col a = ((root i).powerBasis ℚ).basis.equivFun ((B i a : F i) : K i))
    (short : ∀ i (v : Place (F i)) a, |v (B i a : F i)| ≤ m i)
    (table : ∀ i, IsMultiplicationTable (θ i) (T i)) {one : ∀ i, Fin (n i) → ℚ}
    (hOne : ∀ i, (θ i).equivFun.symm (one i) = 1)
    (U : ∀ i, LatData (F i) (Fin 2)) {x : ∀ i, WrittenLattice (n i) 2}
    (enc : ∀ i, IsEncodingOf (θ i) (x i) (U i).lat) (v₀ : ∀ i, Place (F i)) (hjMin : ∀ i, 2 ≤ j i)
    {rows : ∀ i, BinaryRows (n i)} {dets : ∀ i, BinaryDets (n i)}
    {X Xinner : Γ.ι → ℚ} (lowX : ∀ i, 1 ≤ X i) (maxInner : ∀ i, (Xinner i : ℝ) ≤ P i)
    (loA : ∀ i, 1 ≤ A i) (dyadic : ∀ i, IsPow2 (A i : ℚ)) (loP : ∀ i, 2 ≤ P i) (hΘP : ∀ i, Θ i ≤ P i)
    (ratio : Γ.ι → ℕ → ℚ)
    (base : ∀ i, 1+1/(200*(n i : ℝ)) ≤ 4*(A i : ℝ)^2)
    (rates : ∀ i k, 2 ≤ k → 1+1/(200*(n i : ℝ)) ≤ (ratio i k : ℝ))
    (grow : ∀ i, ((2*j i : ℕ) : ℝ) ≤ binarySchedule (A i) (ratio i) (j i-1))
    (rowGood : ∀ i k, k < j i → ((U i).weylN ((2*k) • ω 2 1)).IsMajorized
      (decodeWeylMajorant (θ i) ⟨_,binaryRowRead (rows i) (2*k)⟩).2)
    (rowCap : ∀ i k, k < j i → ((binaryRowRead (rows i) (2*k)).2.2 : ℝ) ≤
      (X i : ℝ)^(2*k)*binarySchedule (A i) (ratio i) k)
    (detGood : ∀ i k, k ≤ 2*j i → ((U i).weylN (k • ω 2 2)).IsMajorized
      (decodeWeylMajorant (θ i) ⟨_,binaryDetRead (dets i) k⟩).2)
    {Bdet : Γ.ι → ℝ} (hBdet : ∀ i, 0 < Bdet i)
    (detCap : ∀ i k, k ≤ 2*j i → ((binaryDetRead (dets i) k).2.2 : ℝ) ≤ (Bdet i)^2)
    (roundBudget : ∀ i, let C := calculus (U i) binaryInterior (j i)
      4*latticeRoundingTheta (n i*m i) (n i) C.nZ*(2 : ℝ)^C.t ≤ P i)
    (shapeBudget : ∀ i, let C := calculus (U i) binaryInterior (j i)
      32 * periodQuadricErrorFactor (n i*m i) (n i) C.nZ * (4608*Real.exp 3*(800*(n i : ℝ))^5) * Bdet i ≤ P i)
    (wide : ∀ i, 512*((n i*(m i)^2 : ℕ) : ℝ)*(n i : ℝ)^2*((Θ i : ℝ)+1) ≤ P i)
    (topDim : ∀ i, writtenShapeRank ((2*j i) • ω 2 1)*n i ≤ D i)
    (subDim : ∀ i (a : AlphaEven binaryInterior (2*j i)), a ≠ ⊥ → writtenShapeRank a.1.nu*n i ≤ D i)
    (hm : PolyU Γ m) (hn : PolyU Γ n) (hj : PolyU Γ j) (hN : PolyU Γ fun i => ((root i).powerBasis ℚ).dim)
    (hBatch : PolyU Γ fun i => sketchBatchSize (n i) (3*nZ 2 (2*j i)) (tg 2 1) (cLow 2))
    (hD₀ : Poly Γ D₀) (hT : Poly Γ T) (ho : Poly Γ one) (hx : Poly Γ x) (hr : Poly Γ rows) (hd : Poly Γ dets)
    (hA : Poly Γ A) (hP : Poly Γ P) (hΘ : Poly Γ Θ) (hX : Poly Γ X) (hXi : Poly Γ Xinner)
    (prev : Poly Γ fun i => binarySchedule (A i) (ratio i) (j i-1))
    (curr : Poly Γ fun i => binarySchedule (A i) (ratio i) (j i)) :
    (Feas Γ (fun i => (baseAns cs).add (sizedPlaneAnswers (n i) power (room i))) fun i =>
      binaryStage (m i) (j i) (A i) (P i) (Θ i) (D₀ i) (T i) (one i) (x i) (X i) (Xinner i)
        (binarySchedule (A i) (ratio i)) (binaryRowRead (rows i)) (binaryDetRead (dets i))) ∧
    Feas Γ (fun i => (baseAns cs).add (sizedPlaneAnswers (n i) power (room i))) fun i =>
      let p := binaryAscentParameters (2*j i) (A i) (P i) ((X i)^(2*j i)*binarySchedule (A i) (ratio i) (j i-1))
      binaryAscent (m i) (j i) (D₀ i) (T i) (one i) (x i)
        (binaryRowRead (rows i)) (binaryDetRead (dets i)) p.center p.level (Θ i)
        p.aspect (Xinner i) (A i) p.transverse p.pullback := by
  let h2j := (Poly.un_const 2).un_mul hj
  let scale := hX.rat_pow h2j
  obtain ⟨asp,level,center,transverse,pullback⟩ :=
    binaryAscentParameters_poly h2j.toPoly hA hP (scale.rat_mul prev)
  have spec (i : Γ.ι) := binaryStage_quadricBudget (m := m i) (Θ := Θ i)
    (T i) (one i) (U i) (hjMin i) (lowX i) (maxInner i) (loA i) (dyadic i) (loP i)
    (hΘP i) (ratio i) (base i) (rates i) (grow i) (binaryRowRead (rows i)) (binaryDetRead (dets i))
    (rowGood i) (rowCap i) (hBdet i) (detCap i) (roundBudget i) (shapeBudget i) (wide i)
  let μ (i : Γ.ι) := Classical.choose (spec i).2.2
  have bounds (i : Γ.ι) := Classical.choose_spec (spec i).2.2
  have initial := binaryAscent_feas (Γ := Γ) (D := D) cs power space root B hB cols short table hOne U enc v₀ hjMin
    (fun i k lt even => by
      obtain ⟨l,hl⟩ := even
      rw [show k = 2*l by omega]
      exact rowGood i l (by omega)) detGood topDim subDim (fun i => (spec i).1) (fun i => (spec i).2.1)
    (μ := μ) (fun i => (bounds i).1) (fun i => (bounds i).2.1) (fun i => (bounds i).2.2.1)
    (fun i => (bounds i).2.2.2) hm hn hj hN hBatch hD₀ hT ho hx hr hd center level hΘ asp hXi
    hA.rat_natCast transverse pullback
  refine ⟨?_,initial⟩
  unfold binaryStage
  exact binaryNormalizeAttempt_feas hn hm.toPoly (binaryFlags h2j.toPoly h2j.bd 1)
    hT ho hx (scale.rat_mul curr) initial

set_option maxHeartbeats 4800000 in
theorem binaryStage_feas {Γ : Ctx} {m n j D Θ A P : Γ.ι → ℕ}
    (cs power : ℕ) {room : Γ.ι → ℕ} (space : PBd Γ room) [∀ i, NeZero (m i)]
    {K : Γ.ι → Type} [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    [∀ i, IsCyclotomicExtension {m i} ℚ (K i)] {ζ : ∀ i, K i}
    {F : ∀ i, IntermediateField ℚ (K i)} [∀ i, IsTotallyReal (F i)]
    {θ : ∀ i, Basis (Fin (n i)) ℚ (F i)} {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    (root : ∀ i, IsPrimitiveRoot (ζ i) (m i))
    (B : ∀ i, Basis (Fin (n i)) ℤ (𝓞 (F i))) (hB : ∀ i a, (B i a : F i) = θ i a)
    {D₀ : ∀ i, Matrix (Fin ((root i).powerBasis ℚ).dim) (Fin (n i)) ℚ}
    (cols : ∀ i a, (D₀ i).col a = ((root i).powerBasis ℚ).basis.equivFun ((B i a : F i) : K i))
    (short : ∀ i (v : Place (F i)) a, |v (B i a : F i)| ≤ m i)
    (table : ∀ i, IsMultiplicationTable (θ i) (T i)) {one : ∀ i, Fin (n i) → ℚ}
    (hOne : ∀ i, (θ i).equivFun.symm (one i) = 1)
    (U : ∀ i, LatData (F i) (Fin 2)) {x : ∀ i, WrittenLattice (n i) 2}
    (enc : ∀ i, IsEncodingOf (θ i) (x i) (U i).lat) (v₀ : ∀ i, Place (F i)) (hjMin : ∀ i, 2 ≤ j i)
    {rows : ∀ i, BinaryRows (n i)} {dets : ∀ i, BinaryDets (n i)}
    {X Xinner : Γ.ι → ℚ} (lowX : ∀ i, 1 ≤ X i) (maxInner : ∀ i, (Xinner i : ℝ) ≤ P i)
    (loA : ∀ i, 1 ≤ A i) (dyadic : ∀ i, IsPow2 (A i : ℚ)) (loP : ∀ i, 2 ≤ P i) (hΘP : ∀ i, Θ i ≤ P i)
    (ratio : Γ.ι → ℕ → ℚ)
    (base : ∀ i, 1+1/(200*(n i : ℝ)) ≤ 4*(A i : ℝ)^2)
    (rates : ∀ i k, 2 ≤ k → 1+1/(200*(n i : ℝ)) ≤ (ratio i k : ℝ))
    (grow : ∀ i, ((2*j i : ℕ) : ℝ) ≤ binarySchedule (A i) (ratio i) (j i-1))
    (rowGood : ∀ i k, k < j i → ((U i).weylN ((2*k) • ω 2 1)).IsMajorized
      (decodeWeylMajorant (θ i) ⟨_,binaryRowRead (rows i) (2*k)⟩).2)
    (rowCap : ∀ i k, k < j i → ((binaryRowRead (rows i) (2*k)).2.2 : ℝ) ≤
      (X i : ℝ)^(2*k)*binarySchedule (A i) (ratio i) k)
    (detGood : ∀ i k, k ≤ 2*j i → ((U i).weylN (k • ω 2 2)).IsMajorized
      (decodeWeylMajorant (θ i) ⟨_,binaryDetRead (dets i) k⟩).2)
    {Bdet : Γ.ι → ℝ} (hBdet : ∀ i, 0 < Bdet i)
    (detCap : ∀ i k, k ≤ 2*j i → ((binaryDetRead (dets i) k).2.2 : ℝ) ≤ (Bdet i)^2)
    (roundBudget : ∀ i, let C := calculus (U i) binaryInterior (j i)
      4*latticeRoundingTheta (n i*m i) (n i) C.nZ*(2 : ℝ)^C.t ≤ P i)
    (shapeBudget : ∀ i, let C := calculus (U i) binaryInterior (j i)
      32 * periodQuadricErrorFactor (n i*m i) (n i) C.nZ * (4608*Real.exp 3*(800*(n i : ℝ))^5) * Bdet i ≤ P i)
    (wide : ∀ i, 512*((n i*(m i)^2 : ℕ) : ℝ)*(n i : ℝ)^2*((Θ i : ℝ)+1) ≤ P i)
    (topDim : ∀ i, writtenShapeRank ((2*j i) • ω 2 1)*n i ≤ D i)
    (subDim : ∀ i (a : AlphaEven binaryInterior (2*j i)), a ≠ ⊥ → writtenShapeRank a.1.nu*n i ≤ D i)
    (hm : PolyU Γ m) (hn : PolyU Γ n) (hj : PolyU Γ j) (hN : PolyU Γ fun i => ((root i).powerBasis ℚ).dim)
    (hBatch : PolyU Γ fun i => sketchBatchSize (n i) (3*nZ 2 (2*j i)) (tg 2 1) (cLow 2))
    (hD₀ : Poly Γ D₀) (hT : Poly Γ T) (ho : Poly Γ one) (hx : Poly Γ x) (hr : Poly Γ rows) (hd : Poly Γ dets)
    (hA : Poly Γ A) (hP : Poly Γ P) (hΘ : Poly Γ Θ) (hX : Poly Γ X) (hXi : Poly Γ Xinner)
    (prev : Poly Γ fun i => binarySchedule (A i) (ratio i) (j i-1))
    (curr : Poly Γ fun i => binarySchedule (A i) (ratio i) (j i)) :
    Feas Γ (fun i => (baseAns cs).add (sizedPlaneAnswers (n i) power (room i))) fun i =>
      binaryStage (m i) (j i) (A i) (P i) (Θ i) (D₀ i) (T i) (one i) (x i) (X i) (Xinner i)
        (binarySchedule (A i) (ratio i)) (binaryRowRead (rows i)) (binaryDetRead (dets i)) := by
  exact (binaryStage_resources cs power space root B hB cols short table hOne U enc v₀ hjMin lowX maxInner
    loA dyadic loP hΘP ratio base rates grow rowGood rowCap detGood hBdet detCap roundBudget shapeBudget
    wide topDim subDim hm hn hj hN hBatch hD₀ hT ho hx hr hd hA hP hΘ hX hXi prev curr).1

end SubexponentialFiltration
