import SubexponentialFiltration.DescendingInputs
import SubexponentialFiltration.NormalizedPassCost
import SubexponentialFiltration.BinaryDescentCost

namespace SubexponentialFiltration

open QL QL.P01 QL.Shape QL.Square PrimeFiltration OneField Matrix Module NumberField

theorem descentTarget_poly {Γ : Ctx} {P c l : Γ.ι → ℕ} {Z : Γ.ι → ℚ}
    (hP : Poly Γ P) (hc : PolyU Γ c) (hl : PolyU Γ l) (hZ : Poly Γ Z) :
    Poly Γ fun i => descentTarget (P i) (c i) (l i) (Z i) := by
  exact (hZ.rat_pow hl).rat_mul ((((QL.Poly.const 2).nat_mul hP).nat_mul hl.un_succ.toPoly).nat_pow
    ((Poly.un_const 4).un_mul hc)).rat_natCast

set_option maxHeartbeats 1800000 in
theorem binaryDescent_abides [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]
    {m n D j : ℕ} [NeZero m] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {m} ℚ K] {ζ : K} {F : IntermediateField ℚ K} [IsTotallyReal F]
    {θ : Basis (Fin n) ℚ F} {T : Fin n → Fin n → Fin n → ℚ}
    (root : IsPrimitiveRoot ζ m) (B : Basis (Fin n) ℤ (𝓞 F)) (hB : ∀ i, (B i : F) = θ i)
    (table : IsMultiplicationTable θ T) (one : Fin n → ℚ) (unit : θ.equivFun.symm one = 1)
    (x : WrittenLattice n 2) (U : LatData F (Fin 2))
    (enc : IsEncodingOf θ x U.lat) (v₀ : Place F) (pos : 0 < j)
    (r : BinaryRowMajorants n) (d : BinaryDetMajorants n)
    (cap : ∀ a : Path (j • ω 2 1) (j • ω 2 1), writtenShapeRank a.shape*n ≤ D)
    (rowGood : ∀ a ≤ j, (U.weylN ((2*(j-a)) • ω 2 1)).IsMajorized
      (decodeWeylMajorant θ ⟨_,r (2*(j-a))⟩).2)
    (detGood : ∀ a ≤ j, (U.weylN (a • ω 2 2)).IsMajorized
      (decodeWeylMajorant θ ⟨_,d a⟩).2)
    (ans : AllowedAnswers SamplingAndCoins) :
    (binaryDescent m j T one x r d).Abides ans (OnInstance D) (fun out => ∀ a ∈ out,
      (U.weylN (j • ω 2 1)).IsMajorized (decodeWeylMajorant θ ⟨_,a⟩).2) := by
  let f (k : ℕ) : ℝ :=
    (decodeWeylMajorant θ ⟨(2*(j-k)) • ω 2 1,r (2*(j-k))⟩).2.logBound +
      (decodeWeylMajorant θ ⟨k • ω 2 2,d k⟩).2.logBound
  let H := ∑ k : Fin (j+1), |f k|
  have estimate (k : ℕ) (hk : k ≤ j) : f k ≤ H := by
    let a : Fin (j+1) := ⟨k, Nat.lt_succ_of_le hk⟩
    have le : |f a| ≤ H := Finset.single_le_sum
      (f := fun t : Fin (j+1) => |f t|) (fun _ _ => abs_nonneg _) (Finset.mem_univ a)
    exact (le_abs_self _).trans le
  have spec := binaryDescent_spec (D := D) root B hB table one unit x U enc v₀ pos
    r d cap rowGood detGood estimate ans
  exact ⟨(fun o out a mem => (spec.1.sure o out a mem).1),spec.1.asks⟩

set_option maxHeartbeats 1800000 in
theorem binaryDescent_sure [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]
    {m n D j : ℕ} [NeZero m] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {m} ℚ K] {ζ : K} {F : IntermediateField ℚ K} [IsTotallyReal F]
    {θ : Basis (Fin n) ℚ F} {T : Fin n → Fin n → Fin n → ℚ}
    (root : IsPrimitiveRoot ζ m) (B : Basis (Fin n) ℤ (𝓞 F)) (hB : ∀ i, (B i : F) = θ i)
    (table : IsMultiplicationTable θ T) (one : Fin n → ℚ) (unit : θ.equivFun.symm one = 1)
    (x : WrittenLattice n 2) (U : LatData F (Fin 2))
    (enc : IsEncodingOf θ x U.lat) (v₀ : Place F) (pos : 0 < j)
    (r : BinaryRowMajorants n) (d : BinaryDetMajorants n)
    (cap : ∀ a : Path (j • ω 2 1) (j • ω 2 1), writtenShapeRank a.shape*n ≤ D)
    (rowGood : ∀ a ≤ j, (U.weylN ((2*(j-a)) • ω 2 1)).IsMajorized
      (decodeWeylMajorant θ ⟨_,r (2*(j-a))⟩).2)
    (detGood : ∀ a ≤ j, (U.weylN (a • ω 2 2)).IsMajorized
      (decodeWeylMajorant θ ⟨_,d a⟩).2)
    (ans : AllowedAnswers SamplingAndCoins) :
    (binaryDescent m j T one x r d).Sure ans (fun out => ∀ a ∈ out,
      (U.weylN (j • ω 2 1)).IsMajorized (decodeWeylMajorant θ ⟨_,a⟩).2) :=
  (binaryDescent_abides root B hB table one unit x U enc v₀ pos r d cap rowGood detGood ans).sure

set_option maxHeartbeats 5500000 in
theorem descendingTable_feas {Γ : Ctx} {m n J P c attempts : Γ.ι → ℕ} [∀ i, NeZero (m i)]
    (cs : ℕ)
    {K : Γ.ι → Type} [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    [∀ i, IsCyclotomicExtension {m i} ℚ (K i)] {ζ : ∀ i, K i}
    {F : ∀ i, IntermediateField ℚ (K i)} [∀ i, IsTotallyReal (F i)]
    {θ : ∀ i, Basis (Fin (n i)) ℚ (F i)}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ} {one : ∀ i, Fin (n i) → ℚ}
    {x : ∀ i, WrittenLattice (n i) 2} {U : ∀ i, LatData (F i) (Fin 2)}
    {Z : Γ.ι → ℚ} {initial : ∀ i, BinaryRows (n i)} {det : ∀ i, BinaryDets (n i)}
    (root : ∀ i, IsPrimitiveRoot (ζ i) (m i))
    (table : ∀ i, IsMultiplicationTable (θ i) (T i)) (unit : ∀ i, (θ i).equivFun.symm (one i) = 1)
    (short : ∀ i (v : Place (F i)), ∑ j, |v (θ i j)| ≤ ((n i*m i : ℕ) : ℝ))
    (B : ∀ i, Basis (Fin (n i)) ℤ (𝓞 (F i))) (hB : ∀ i a, (B i a : F i) = θ i a)
    (enc : ∀ i, IsEncodingOf (θ i) (x i) (U i).lat) (v₀ : ∀ i, Place (F i))
    (hn : PolyU Γ n) (hm : Poly Γ m) (hT : Poly Γ T) (ho : Poly Γ one) (hx : Poly Γ x)
    (hJ : PolyU Γ J) (hi : Poly Γ initial) (ht : PolyU Γ attempts) (hDet : Poly Γ det)
    (hP : Poly Γ P) (hc : PolyU Γ c) (hZ : Poly Γ Z)
    (rowGood : ∀ i j rows, 2 ≤ j → j ≤ J i → DescendingRows (θ i) (U i) (Z i) (P i) (c i) (J i) j (initial i) rows →
      ∀ a ≤ j, ((U i).weylN ((2*(j-a)) • ω 2 1)).IsMajorized
        (decodeWeylMajorant (θ i) ⟨_,binaryRowRead rows (2*(j-a))⟩).2)
    (detGood : ∀ i a, a ≤ J i → ((U i).weylN (a • ω 2 2)).IsMajorized
        (decodeWeylMajorant (θ i) ⟨_,binaryDetRead (det i) a⟩).2) :
    Feas Γ (fun _ => baseAns cs) fun i =>
      descendingTable (m i) (J i) (P i) (c i) (attempts i) (T i) (one i) (x i)
        (Z i) (initial i) (binaryDetRead (det i)) := by
  let l (i : Γ.ι) := (List.range' 2 (J i-1)).reverse
  let I (i : Γ.ι) (u : List ℕ) :=
    DescendingRows (θ i) (U i) (Z i) (P i) (c i) (J i) (J i-u.length) (initial i)
  let body (i : Γ.ι) (j : ℕ) (rows : BinaryRows (n i)) :=
    binaryDescent (m i) j (T i) (one i) (x i) (binaryRowRead rows) (binaryDetRead (det i))
  let Δ := Γ.ext (fun _ => ℕ) fun i j => j ∈ l i
  have j : PolyU Δ (fun i => i.2.1) := PolyU.of_bd Poly.var (hJ.bd.weaken.of_le fun i => by
    have h : i.2.1 ∈ List.range' 2 (J i.1-1) := List.mem_reverse.mp i.2.2
    have a := List.mem_range'_1.mp h
    omega)
  let Ω := Γ.ext (fun i => ℕ × BinaryRows (n i))
    (fun i a => ∃ u v, l i = u ++ a.1 :: v ∧ I i u a.2)
  have arg : Poly Ω (fun i => i.2.1) := Poly.var
  have geom (i : Ω.ι) :
      (∀ a ≤ i.2.1.1, ((U i.1).weylN ((2*(i.2.1.1-a)) • ω 2 1)).IsMajorized
        (decodeWeylMajorant (θ i.1) ⟨_,binaryRowRead i.2.1.2 (2*(i.2.1.1-a))⟩).2) ∧ i.2.1.1 ≤ J i.1 := by
    obtain ⟨u,v,eq,inv⟩ := i.2.2
    obtain ⟨idx,lo,hi⟩ := descending_enumeration eq
    exact ⟨rowGood i.1 i.2.1.1 i.2.1.2 lo hi (idx.symm ▸ inv), hi⟩
  have localIndex : PolyU Ω (fun i => i.2.1.1) :=
    PolyU.of_bd arg.fst (hJ.bd.weaken.of_le fun i => (geom i).2)
  have round : Feas Ω (fun _ => baseAns cs) (fun i => body i.1 i.2.1.1 i.2.1.2) :=
    binaryDescent_feas (Γ := Ω) (U := fun i => U i.1) cs (fun i => table i.1) (fun i => unit i.1) hm.weaken
      (fun i => NeZero.pos (m i.1)) hn.weaken localIndex hT.weaken ho.weaken hx.weaken arg.snd hDet.weaken
      (fun i a => by
        have le := (binaryDescendShape a).1
        have spec := binaryDescendComponent_spec (table i.1) (one i.1) (unit i.1) (U i.1)
          (binaryRowRead i.2.1.2) (binaryDetRead (det i.1)) a ((geom i).1 _ le)
          (detGood i.1 _ (le.trans (geom i).2))
        exact spec.1.s_pos)
  have hl : Poly Γ l := (Poly.list_range' (QL.Poly.const 2) (hJ.un_sub (Poly.un_const 1))).list_reverse
  have first : ∀ i, I i [] (initial i) := fun i =>
    ⟨fun _ lo hi => (not_lt_of_ge hi lo).elim,fun _ _ => rfl⟩
  unfold descendingTable descendingStage
  refine binaryNormalizedPass_feas (trial := body) I first ?_ ?_ table unit short B hB enc v₀
    hn hm hT ho hx hl hi ht j (descentTarget_poly hP.weaken hc.weaken j hZ.weaken) round
  · intro i u j v rows eq inv a good scale
    obtain ⟨idx,lo,hi⟩ := descending_enumeration eq
    have old : DescendingRows (θ i) (U i) (Z i) (P i) (c i) (J i) j (initial i) rows := idx.symm ▸ inv
    have len : J i-(u ++ [j]).length = j-1 := by simp; omega
    change DescendingRows (θ i) (U i) (Z i) (P i) (c i) (J i) (J i-(u ++ [j]).length) (initial i) _
    rw [len]
    exact descendingRows_insert (by omega) hi old ⟨good,scale⟩
  · intro i u j v rows eq inv a out
    obtain ⟨idx,lo,hi⟩ := descending_enumeration eq
    exact binaryDescent_sure (D := (2*j+1)*n i) (root i) (B i) (hB i) (table i) (one i)
      (unit i) (x i) (U i) (enc i) (v₀ i) (by omega) (binaryRowRead rows) (binaryDetRead (det i))
      (fun a => Nat.mul_le_mul_right _ (binaryDescent_rankBound a))
      (rowGood i j rows lo hi (idx.symm ▸ inv)) (fun k hk => detGood i k (hk.trans hi)) (baseAns cs) _ out a rfl

end SubexponentialFiltration
