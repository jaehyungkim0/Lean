import SubexponentialFiltration.CalibratedDescent
import SubexponentialFiltration.DescendingTableCost
import SubexponentialFiltration.BinaryEndingCost

namespace SubexponentialFiltration

open QL QL.P01 QL.Shape QL.Square PrimeFiltration OneField Matrix Module NumberField

set_option maxHeartbeats 1900000 in
theorem descendingTable_abides [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]
    {m n J P c attempts : ℕ} [NeZero m] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {m} ℚ K] {ζ : K} {F : IntermediateField ℚ K} [IsTotallyReal F]
    {θ : Basis (Fin n) ℚ F} {T : Fin n → Fin n → Fin n → ℚ}
    (root : IsPrimitiveRoot ζ m) (B : Basis (Fin n) ℤ (𝓞 F)) (hB : ∀ i, (B i : F) = θ i)
    (short : ∀ v : Place F, ∑ i, |v (θ i)| ≤ ((n*m : ℕ) : ℝ))
    (table : IsMultiplicationTable θ T) (one : Fin n → ℚ) (unit : θ.equivFun.symm one = 1)
    (x : WrittenLattice n 2) (U : LatData F (Fin 2)) (enc : IsEncodingOf θ x U.lat)
    (v₀ : Place F) (hJ : 1 ≤ J) (Z : ℚ) (initial : BinaryRows n) (det : BinaryDetMajorants n)
    (rowGood : ∀ j rows, 2 ≤ j → j ≤ J → DescendingRows θ U Z P c J j initial rows →
      ∀ a ≤ j, (U.weylN ((2*(j-a)) • ω 2 1)).IsMajorized
        (decodeWeylMajorant θ ⟨_,binaryRowRead rows (2*(j-a))⟩).2)
    (detGood : ∀ a ≤ J, (U.weylN (a • ω 2 2)).IsMajorized (decodeWeylMajorant θ ⟨_,det a⟩).2)
    (ans : AllowedAnswers SamplingAndCoins) :
    (descendingTable m J P c attempts T one x Z initial det).Abides ans (OnInstance ((2*J+1)*n))
      (fun out => ∀ rows ∈ out, DescendingRows θ U Z P c J 1 initial rows) := by
  let I (u : List ℕ) := DescendingRows θ U Z P c J (J-u.length) initial
  let indices := (List.range' 2 (J-1)).reverse
  let step j rows := descendingStage m j P c T one x Z (binaryRowRead rows) det
  have first : I [] initial := ⟨fun _ h hi => (not_lt_of_ge hi h).elim,fun _ _ => rfl⟩
  have last : J-indices.length = 1 := by simp [indices]; omega
  have preserve u j v rows (eq : indices = u ++ j :: v) (inv : I u rows) (a : StoredRow n j)
      (out : (step j rows).Out ans (some a) ∨ (step j rows).Out gauss.ans (some a)) :
      I (u ++ [j]) (⟨j,a⟩ :: rows) := by
    obtain ⟨e,lo,hi⟩ := descending_enumeration eq
    have old : DescendingRows θ U Z P c J j initial rows := e.symm ▸ inv
    have good (answers : AllowedAnswers SamplingAndCoins) (trace : (step j rows).Out answers (some a)) := by
      have raw := binaryDescent_sure (D := (2*j+1)*n) root B hB table one unit x U enc v₀
        (by omega : 0 < j) (binaryRowRead rows) det
        (fun a => Nat.mul_le_mul_right _ (binaryDescent_rankBound a))
        (rowGood j rows lo hi old) (fun k hk => detGood k (hk.trans hi)) answers
      exact binaryNormalizeAttempt_sound table one unit short x U enc v₀ (j • ω 2 1)
        (descentTarget P c j Z) (binaryDescent m j T one x (binaryRowRead rows) det) answers raw _ trace a rfl
    have len : J-(u ++ [j]).length = j-1 := by simp; omega
    change DescendingRows θ U Z P c J (J-(u ++ [j]).length) initial _
    rw [len]
    exact descendingRows_insert (by omega) hi old (out.elim (good ans) (good gauss.ans))
  have sure := (binaryPass_spec (attempts := attempts) (step := step) (indices := indices)
    (degree := id) ans gauss I first preserve 1 (fun _ _ _ _ _ _ => Alg.prob_le_one)).1
  constructor
  · refine sure.mono (fun out h rows mem => ?_)
    have inv := h rows mem
    change DescendingRows θ U Z P c J (J-indices.length) initial rows at inv
    rwa [last] at inv
  · unfold descendingTable binaryPass
    apply Alg.Asks.bind
    · refine Alg.Asks.forEachUntil (ans := ans) (l := indices) (f := binaryPassRound id attempts step)
        (ok := OnInstance ((2*J+1)*n)) I first ?_ ?_
      · intro u j v rows next eq inv o
        obtain ⟨answer,before,after⟩ := Alg.out_bind.mp o
        have res := Alg.out_step.mp after
        cases answer with
        | none => contradiction
        | some a =>
          have eq' : next = (⟨j,a⟩ :: rows) := Sum.inl.inj res
          subst next
          exact preserve u j v rows eq inv a (.inl (Alg.out_tries before))
      · intro u j v rows eq inv
        obtain ⟨idx,lo,hi⟩ := descending_enumeration eq
        have raw := binaryDescent_abides (D := (2*J+1)*n) root B hB table one unit x U enc v₀
          (by omega : 0 < j) (binaryRowRead rows) det
          (fun a => Nat.mul_le_mul_right _ ((binaryDescent_rankBound a).trans (by omega)))
          (rowGood j rows lo hi (idx.symm ▸ inv)) (fun k hk => detGood k (hk.trans hi)) ans
        have stage : (step j rows).Asks ans (OnInstance ((2*J+1)*n)) :=
          raw.asks.bind (fun _ _ => .step)
        exact stage.tries.bind (fun _ _ => .step)
    · exact fun _ _ => .step

theorem completeBinaryDescent_asks [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]
    {m n J P c attempts : ℕ} [NeZero m] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {m} ℚ K] {ζ : K} {F : IntermediateField ℚ K} [IsTotallyReal F]
    {θ : Basis (Fin n) ℚ F} {T : Fin n → Fin n → Fin n → ℚ}
    (root : IsPrimitiveRoot ζ m) (B : Basis (Fin n) ℤ (𝓞 F)) (hB : ∀ i, (B i : F) = θ i)
    (short : ∀ v : Place F, ∑ i, |v (θ i)| ≤ ((n*m : ℕ) : ℝ))
    (table : IsMultiplicationTable θ T) (one : Fin n → ℚ) (unit : θ.equivFun.symm one = 1)
    (x : WrittenLattice n 2) (U : LatData F (Fin 2)) (enc : IsEncodingOf θ x U.lat)
    (v₀ : Place F) (hJ : 1 ≤ J) {X Z : ℚ} {S : ℕ → ℚ} (hZ : 1 ≤ Z)
    (initial : BinaryRows n) (det : BinaryDetMajorants n)
    (asc : AscendingRows θ U X S (J+1) initial)
    (cap : ∀ l ≤ J, ∀ k ≤ l, (2*k ≤ l ∨ J < 2*k) → X^(2*k)*S k ≤ descentTarget P c (2*l) Z)
    (detGood : ∀ a ≤ J, (U.weylN (a • ω 2 2)).IsMajorized (decodeWeylMajorant θ ⟨_,det a⟩).2)
    (ans : AllowedAnswers SamplingAndCoins) :
    (completeBinaryDescent m J P c attempts T one x Z initial det).Asks ans (OnInstance ((2*J+1)*n)) := by
  have input (j : ℕ) (rows : BinaryRows n) (le : j ≤ J)
      (inv : DescendingRows θ U Z P c J j initial rows) :=
    fun a ha => (descendingInputs le hZ asc inv (cap j le) a ha).1
  have start := descendingTable_abides (attempts := attempts) root B hB short table one unit x U enc v₀ hJ Z
    initial det (fun j rows _ le => input j rows le) detGood ans
  unfold completeBinaryDescent
  refine Alg.Asks.andThen start.asks fun rows out => ?_
  have good := start.sure _ out rows rfl
  have raw := binaryDescent_abides (D := (2*J+1)*n) root B hB table one unit x U enc v₀
    (by decide : 0 < 1) (binaryRowRead rows) det
    (fun a => Nat.mul_le_mul_right _ ((binaryDescent_rankBound a).trans (by omega)))
    (input 1 rows hJ good) (fun a ha => detGood a (ha.trans hJ)) ans
  exact (raw.asks.bind (fun _ _ => Alg.Asks.step)).tries

set_option maxHeartbeats 3200000 in
theorem completeBinaryDescent_feas {Γ : Ctx} {m n J P c attempts : Γ.ι → ℕ} [∀ i, NeZero (m i)]
    (cs : ℕ)
    {K : Γ.ι → Type} [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    [∀ i, IsCyclotomicExtension {m i} ℚ (K i)] {ζ : ∀ i, K i}
    {F : ∀ i, IntermediateField ℚ (K i)} [∀ i, IsTotallyReal (F i)]
    {θ : ∀ i, Basis (Fin (n i)) ℚ (F i)}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ} {one : ∀ i, Fin (n i) → ℚ}
    {x : ∀ i, WrittenLattice (n i) 2} {U : ∀ i, LatData (F i) (Fin 2)}
    {Z X : Γ.ι → ℚ} {S : Γ.ι → ℕ → ℚ} {initial : ∀ i, BinaryRows (n i)}
    {det : ∀ i, BinaryDets (n i)}
    (root : ∀ i, IsPrimitiveRoot (ζ i) (m i))
    (table : ∀ i, IsMultiplicationTable (θ i) (T i)) (unit : ∀ i, (θ i).equivFun.symm (one i) = 1)
    (short : ∀ i (v : Place (F i)), ∑ j, |v (θ i j)| ≤ ((n i*m i : ℕ) : ℝ))
    (B : ∀ i, Basis (Fin (n i)) ℤ (𝓞 (F i))) (hB : ∀ i a, (B i a : F i) = θ i a)
    (enc : ∀ i, IsEncodingOf (θ i) (x i) (U i).lat) (v₀ : ∀ i, Place (F i))
    (hJpos : ∀ i, 1 ≤ J i) (zOne : ∀ i, 1 ≤ Z i)
    (asc : ∀ i, AscendingRows (θ i) (U i) (X i) (S i) (J i+1) (initial i))
    (cap : ∀ i l, l ≤ J i → ∀ k ≤ l, (2*k ≤ l ∨ J i < 2*k) →
      (X i)^(2*k)*S i k ≤ descentTarget (P i) (c i) (2*l) (Z i))
    (detGood : ∀ i a, a ≤ J i → ((U i).weylN (a • ω 2 2)).IsMajorized
      (decodeWeylMajorant (θ i) ⟨_,binaryDetRead (det i) a⟩).2)
    (hn : PolyU Γ n) (hm : Poly Γ m) (hT : Poly Γ T) (ho : Poly Γ one) (hx : Poly Γ x)
    (hJ : PolyU Γ J) (hi : Poly Γ initial) (ht : PolyU Γ attempts) (hd : Poly Γ det)
    (hP : Poly Γ P) (hc : PolyU Γ c) (hZ : Poly Γ Z) :
    Feas Γ (fun _ => baseAns cs) fun i =>
      completeBinaryDescent (m i) (J i) (P i) (c i) (attempts i) (T i) (one i) (x i)
        (Z i) (initial i) (binaryDetRead (det i)) := by
  have input (i : Γ.ι) (j : ℕ) (rows : BinaryRows (n i)) (le : j ≤ J i)
      (inv : DescendingRows (θ i) (U i) (Z i) (P i) (c i) (J i) j (initial i) rows) :=
    fun a ha => (descendingInputs le (zOne i) (asc i) inv (cap i j le) a ha).1
  let run (i : Γ.ι) := descendingTable (m i) (J i) (P i) (c i) (attempts i) (T i) (one i) (x i)
    (Z i) (initial i) (binaryDetRead (det i))
  have feasible : Feas Γ (fun _ => baseAns cs) run :=
    descendingTable_feas cs root table unit short B hB enc v₀ hn hm hT ho hx hJ hi ht hd hP hc hZ
      (fun i j rows _ le => input i j rows le) detGood
  let Δ := Γ.ext (fun i => BinaryRows (n i)) (fun i a => (run i).Out (baseAns cs) (some a))
  have good (i : Δ.ι) :=
    (descendingTable_abides (root i.1) (B i.1) (hB i.1) (short i.1) (table i.1) (one i.1) (unit i.1)
      (x i.1) (U i.1) (enc i.1) (v₀ i.1) (hJpos i.1) (Z i.1) (initial i.1) (binaryDetRead (det i.1))
      (fun j rows _ le => input i.1 j rows le) (detGood i.1) (baseAns cs)).sure _ i.2.2 i.2.1 rfl
  unfold completeBinaryDescent
  refine feasible.andThen (Feas.tries ht.weaken ?_)
  exact binaryEnding_feas (Γ := Δ) (U := fun i => U i.1) cs
    (fun i => table i.1) (fun i => unit i.1) hm.weaken (fun i => NeZero.pos (m i.1))
    hn.weaken hT.weaken ho.weaken hx.weaken Poly.var hd.weaken
    (fun i => input i.1 1 i.2.1 (hJpos i.1) (good i))
    (fun i a ha => detGood i.1 a (ha.trans (hJpos i.1)))

end SubexponentialFiltration
