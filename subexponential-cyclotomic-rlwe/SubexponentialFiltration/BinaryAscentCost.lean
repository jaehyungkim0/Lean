import SubexponentialFiltration.PreparedAscentCost
import SubexponentialFiltration.BinaryAscentSpec
import PrimeFiltration.PeriodTableauLowRankCost

namespace SubexponentialFiltration

open QL QL.P01 QL.Shape QL.Square QL.Descent PrimeFiltration OneField Matrix Module NumberField

set_option maxHeartbeats 5000000 in
theorem binaryAscent_feas {Γ : Ctx} {m n j D Θ : Γ.ι → ℕ}
    (cs power : ℕ) {replyRoom : Γ.ι → ℕ} (space : PBd Γ replyRoom) [∀ i, NeZero (m i)]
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
    (rowGood : ∀ i k, k < 2*j i → Even k → ((U i).weylN (k • ω 2 1)).IsMajorized
      (decodeWeylMajorant (θ i) ⟨_,binaryRowRead (rows i) k⟩).2)
    (detGood : ∀ i k, k ≤ 2*j i → ((U i).weylN (k • ω 2 2)).IsMajorized
      (decodeWeylMajorant (θ i) ⟨_,binaryDetRead (dets i) k⟩).2)
    (topDim : ∀ i, writtenShapeRank ((2*j i) • ω 2 1)*n i ≤ D i)
    (subDim : ∀ i (a : AlphaEven binaryInterior (2*j i)), a ≠ ⊥ → writtenShapeRank a.1.nu*n i ≤ D i)
    {I lam X A ρ b : Γ.ι → ℚ} {R : Γ.ι → ℕ} (hI : ∀ i, 0 < I i) (hLam : ∀ i, 0 < lam i)
    {μ : Γ.ι → ℝ} (hμ : ∀ i, 0 < μ i)
    (weighted : ∀ i, let C := calculus (U i) binaryInterior (j i)
      ∑ a with a ≠ ⊥, (C.w a : ℝ) * Real.sqrt
        (binaryAscendComponent (T i) (one i) (binaryRowRead (rows i)) (binaryDetRead (dets i)) a.1).2.2 ≤ μ i)
    (refBudget : ∀ i, let C := calculus (U i) binaryInterior (j i)
      latticeRoundingTheta (n i*m i) (finrank ℚ (F i)) C.nZ *
        Real.sqrt (binaryAscentTop (j i) (T i) (one i) (binaryRowRead (rows i))).2.2 * (2 : ℝ)^C.t ≤ (I i/4 : ℚ))
    (shapeBudget : ∀ i, let C := calculus (U i) binaryInterior (j i)
      32 * periodQuadricErrorFactor (n i*m i) (finrank ℚ (F i)) C.nZ * μ i ≤ (lam i : ℝ))
    (hm : PolyU Γ m) (hn : PolyU Γ n) (hj : PolyU Γ j) (hN : PolyU Γ fun i => ((root i).powerBasis ℚ).dim)
    (hBatch : PolyU Γ fun i => sketchBatchSize (n i) (3*nZ 2 (2*j i)) (tg 2 1) (cLow 2))
    (hD₀ : Poly Γ D₀) (hT : Poly Γ T) (ho : Poly Γ one) (hx : Poly Γ x) (hr : Poly Γ rows) (hd : Poly Γ dets)
    (hIp : Poly Γ I) (hLp : Poly Γ lam) (hΘ : Poly Γ Θ) (hR : Poly Γ R)
    (hX : Poly Γ X) (hA : Poly Γ A) (hρ : Poly Γ ρ) (hb : Poly Γ b) :
    Feas Γ (fun i => (baseAns cs).add (sizedPlaneAnswers (n i) power (replyRoom i))) fun i =>
      binaryAscent (m i) (j i) (D₀ i) (T i) (one i) (x i)
        (binaryRowRead (rows i)) (binaryDetRead (dets i)) (I i) (lam i) (Θ i) (R i) (X i) (A i) (ρ i) (b i) := by
  let two : PolyU Γ (fun _ => 2) := Poly.un_const 2
  let h2j := two.un_mul hj
  let ν (i : Γ.ι) := (2*j i) • ω 2 1
  let e (i : Γ.ι) := Enumeration.equiv (SST (ν i))
  let f (i : Γ.ι) := Enumeration.equiv (SST (j i • ω 2 1))
  let Ta (i : Γ.ι) := AlphaEven binaryInterior (2*j i)
  let r (i : Γ.ι) := writtenShapeRank (ν i)
  let p (i : Γ.ι) (a : Ta i) := Enumeration.equiv (SST a.1.nu)
  let top (i : Γ.ι) := binaryAscentTop (j i) (T i) (one i) (binaryRowRead (rows i))
  let child (i : Γ.ι) (a : Ta i) :=
    binaryAscendComponent (T i) (one i) (binaryRowRead (rows i)) (binaryDetRead (dets i)) a.1
  let major₀ (i : Γ.ι) := (decodeWeylMajorant (θ i) ⟨ν i,top i⟩).2
  let major (i : Γ.ι) (a : Ta i) := (decodeWeylMajorant (θ i) ⟨a.1.nu,child i a⟩).2
  let parts (i : Γ.ι) (a : Ta i) := ((child i a).1,(child i a).2.1)
  have good₀ (i : Γ.ι) : (calculus (U i) binaryInterior (j i)).L.IsMajorized (major₀ i) :=
    (binaryAscentTop_spec (table i) (one i) (hOne i) (U i) (show 1 ≤ j i by have := hjMin i; omega)
      (binaryRowRead (rows i)) (rowGood i 2 (by have := hjMin i; omega) ⟨1,rfl⟩)
      (rowGood i (2*j i-2) (by have := hjMin i; omega) ⟨j i-1,by omega⟩)).1
  have good (i : Γ.ι) (a : Ta i) (ne : a ≠ ⊥) :
      ((calculus (U i) binaryInterior (j i)).fil.L a).IsMajorized (major i a) := by
    have s := (valid_calculus (U i) binaryInterior (j i) (hjMin i)).size_lt_two a
    have lower : 2 ≤ a.1.size := by
      by_contra! lt
      exact ne (s.1 lt)
    have index : 2*j i-a.1.size < 2*j i := Nat.sub_lt (by have := hjMin i; omega) (by omega)
    exact (binaryAscendComponent_spec (table i) (one i) (hOne i) (U i)
      (binaryRowRead (rows i)) (binaryDetRead (dets i)) a.1 (rowGood i _ index (by
        obtain ⟨t, ht⟩ := a.2
        exact ⟨j i-t, by omega⟩)) (detGood i _ (binaryShape_size_le a.1))).1
  have decode (i : Γ.ι) {v : Shape 2} (w : WrittenNormalizedMajorant (n i) (writtenShapeRank v)) :
      let e := Enumeration.equiv (SST v)
      w.1.map (θ i).equivFun.symm = (decodeWeylMajorant (θ i) ⟨v,w⟩).2.φ.submatrix e e ∧
      w.2.1.map (θ i).equivFun.symm = (decodeWeylMajorant (θ i) ⟨v,w⟩).2.G.submatrix e e := by
    intro e
    constructor <;> ext a b <;> simp [decodeWeylMajorant,decodeTableauForm,e]
  have roomBound : PBd Γ (fun i => room 2 (2*(2*j i))) := by
    simpa only [cols_smul,cols_ω one_pos one_le_two,mul_one] using binaryRoomDouble h2j.bd
  obtain ⟨hTop,hParts,hScales⟩ :=
    binaryAscentData_poly hn hj (fun i => (by have := hjMin i; omega)) hT ho hr hd
  let pre (i : Γ.ι) := independentQuadric (m i) (D₀ i) (T i) (one i) (x i) (e i) (f i) (p i)
    (top i).1 (top i).2.1 (I i) (lam i) (parts i) (fun a => (child i a).2.2)
  have prep : Feas Γ (fun _ => baseAns cs) pre :=
    independentQuadric_feas (Γ := Γ) (δ := fun _ => 2) (g := fun _ => 1) (j := j)
      (hg := fun _ => binaryInterior) cs root hB cols short table hOne U v₀ hjMin enc major₀ major
      hI hLam hμ good₀ good (fun i => (decode i (top i)).1) (fun i => (decode i (top i)).2)
      (fun i a _ => (decode i (child i a)).1) (fun i a _ => (decode i (child i a)).2)
      topDim subDim weighted refBudget shapeBudget hm hN hn two (QL.Poly.const 1) hj hIp hLp
      roomBound hBatch hD₀ hT ho hx hTop.fst hTop.snd.fst hParts hScales
  let answers (i : Γ.ι) := (baseAns cs).add (sizedPlaneAnswers (n i) power (replyRoom i))
  let T0 (i : Γ.ι) := (Fin (r i) → Fin (n i) → ℚ) × WrittenCovariance (n := n i) (r := r i) ×
    WrittenCovariance (n := n i) (r := r i)
  let Δ := Γ.ext T0 fun i a => (pre i).inl.Out (answers i) (some a)
  have a : Poly Δ (fun i => i.2.1) := Poly.var
  unfold binaryAscent
  refine (Feas.inl (ans := answers) prep).andThen ?_
  exact binaryPreparedAscent_feas (Γ := Δ) cs power space.weaken hm.toPoly.weaken hn.weaken hj.weaken
    hT.weaken ho.weaken hx.weaken hR.rat_natCast.weaken hX.weaken hA.weaken
    (hΘ.rat_natCast.rat_mul hLp).weaken hρ.weaken hb.weaken a.snd.fst a.snd.snd a.fst

end SubexponentialFiltration
