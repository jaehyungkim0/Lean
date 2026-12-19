import SubexponentialFiltration.BinaryProductsCost
import SubexponentialFiltration.BinaryHistorySize
import SubexponentialFiltration.BinaryScaleCost

namespace SubexponentialFiltration

open QL QL.P01 QL.Shape PrimeFiltration OneField Matrix Module NumberField

set_option maxHeartbeats 4400000 in
theorem binaryNormalizedPass_feas {Γ : Ctx} {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)]
    {ans : ∀ i, AllowedAnswers (S i)} {n m attempts : Γ.ι → ℕ}
    {F : Γ.ι → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)] [∀ i, IsTotallyReal (F i)]
    {θ : ∀ i, Basis (Fin (n i)) ℚ (F i)}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ} {one : ∀ i, Fin (n i) → ℚ}
    {x : ∀ i, WrittenLattice (n i) 2} {U : ∀ i, LatData (F i) (Fin 2)}
    {indices : Γ.ι → List ℕ} {degree : Γ.ι → ℕ → ℕ} {target : Γ.ι → ℕ → ℚ}
    {initial : ∀ i, BinaryRows (n i)}
    {trial : ∀ i j, BinaryRows (n i) → Alg (S i) (Option (StoredRow (n i) (degree i j)))}
    (I : ∀ i, List ℕ → BinaryRows (n i) → Prop)
    (start : ∀ i, I i [] (initial i))
    (preserve : ∀ i u j v rows, indices i = u ++ j :: v → I i u rows →
      ∀ a : StoredRow (n i) (degree i j),
        ((U i).weylN (degree i j • ω 2 1)).IsMajorized (decodeWeylMajorant (θ i) ⟨_,a⟩).2 →
        a.2.2 = target i j → I i (u ++ [j]) (⟨degree i j,a⟩ :: rows))
    (sound : ∀ i u j v rows, indices i = u ++ j :: v → I i u rows →
      ∀ a : StoredRow (n i) (degree i j), (trial i j rows).Out (ans i) (some a) →
      ((U i).weylN (degree i j • ω 2 1)).IsMajorized (decodeWeylMajorant (θ i) ⟨_,a⟩).2)
    (table : ∀ i, IsMultiplicationTable (θ i) (T i)) (unit : ∀ i, (θ i).equivFun.symm (one i) = 1)
    (short : ∀ i (v : Place (F i)), ∑ j, |v (θ i j)| ≤ ((n i*m i : ℕ) : ℝ))
    (B : ∀ i, Basis (Fin (n i)) ℤ (𝓞 (F i))) (hB : ∀ i j, (B i j : F i) = θ i j)
    (enc : ∀ i, IsEncodingOf (θ i) (x i) (U i).lat) (v₀ : ∀ i, Place (F i))
    (hn : PolyU Γ n) (hm : Poly Γ m) (hT : Poly Γ T) (ho : Poly Γ one) (hx : Poly Γ x)
    (hi : Poly Γ indices) (hs : Poly Γ initial) (ht : PolyU Γ attempts) :
    let Δ := Γ.ext (fun _ => ℕ) fun i a => a ∈ indices i
    PolyU Δ (fun i => degree i.1 i.2.1) →
    Poly Δ (fun i => target i.1 i.2.1) →
    let Ω := Γ.ext (fun i => ℕ × BinaryRows (n i))
      (fun i a => ∃ u v, indices i = u ++ a.1 :: v ∧ I i u a.2)
    Feas Ω (fun i => ans i.1) (fun i => trial i.1 i.2.1.1 i.2.1.2) →
    Feas Γ ans fun i => binaryPass (indices i) (degree i) (attempts i) (initial i)
      (fun j rows => binaryNormalizeAttempt (m i) (T i) (one i) (x i) (degree i j • ω 2 1)
        (target i j) (trial i j rows)) := by
  intro Δ hdegree htarget Ω feasibility
  let G (i : Γ.ι) (j : ℕ) (a : StoredRow (n i) (degree i j)) :=
    ((U i).weylN (degree i j • ω 2 1)).IsMajorized (decodeWeylMajorant (θ i) ⟨_,a⟩).2
  let P (i : Γ.ι) (j : ℕ) (a : StoredRow (n i) (degree i j)) :=
    ∃ raw, 4*raw.2.2 ≤ target i j ∧ G i j raw ∧
      a = binaryNormalize (m i) (T i) (one i) (x i) (degree i j • ω 2 1) (target i j) raw
  let step (i : Γ.ι) (j : ℕ) (rows : BinaryRows (n i)) :=
    binaryNormalizeAttempt (m i) (T i) (one i) (x i) (degree i j • ω 2 1) (target i j) (trial i j rows)
  let J (i : Γ.ι) (u : List ℕ) (rows : BinaryRows (n i)) :=
    I i u rows ∧ rows.length ≤ (initial i).length + u.length ∧
      ∀ a ∈ rows, a ∈ initial i ∨ ∃ j ∈ indices i, ∃ v, P i j v ∧ a = ⟨degree i j,v⟩
  have rowSmall : Small Δ (fun i => StoredRow (n i.1) (degree i.1 i.2.1))
      (fun i => P i.1 i.2.1) :=
    binaryNormalize_small hn.weaken hm.weaken hT.weaken ho.weaken hx.weaken
      (binaryFlags hdegree.toPoly hdegree.bd 1) htarget
      (fun i => table i.1) (fun i => unit i.1) (fun i => short i.1) (fun i => B i.1) (fun i => hB i.1)
      (fun i => enc i.1) (fun i => v₀ i.1)
  have hist := binaryHistory_small (P := P) hi hs hdegree.toPoly rowSmall
  have states : Small Γ (fun i => BinaryRows (n i))
      (fun i rows => ∃ u v, indices i = u ++ v ∧ J i u rows) := by
    refine hist.mono ?_
    rintro i rows ⟨u,v,eq,inv⟩
    exact ⟨inv.2.1.trans (Nat.add_le_add_left (by rw [eq,List.length_append]; omega) _),inv.2.2⟩
  have init : ∀ i, J i [] (initial i) := fun i => ⟨start i,by simp,fun _ h => .inl h⟩
  have ins (i : Γ.ι) (u : List ℕ) (j : ℕ) (v : List ℕ) (rows : BinaryRows (n i))
      (eq : indices i = u ++ j :: v) (inv : J i u rows)
      (a : StoredRow (n i) (degree i j)) (out : (step i j rows).Out (ans i) (some a)) :
      J i (u ++ [j]) (⟨degree i j,a⟩ :: rows) := by
    obtain ⟨raw,trace,safe,rfl⟩ :=
      binaryNormalizeAttempt_preimage (m i) (T i) (one i) (x i) (degree i j • ω 2 1)
        (target i j) (trial i j rows) (ans i) out
    have good := sound i u j v rows eq inv.1 raw trace
    have exact := binaryNormalize_spec (table i) (one i) (unit i) (short i) (x i) (U i) (enc i) (v₀ i)
      (degree i j • ω 2 1) (target i j) raw safe good
    refine ⟨preserve i u j v rows eq inv.1 _ exact.1 exact.2, ?_,?_⟩
    · simp only [List.length_cons,List.length_append]
      omega
    · intro b mem
      rcases List.mem_cons.mp mem with eq' | rest
      · refine .inr ⟨j, by rw [eq]; simp, _, ⟨raw,safe,good,rfl⟩,eq'⟩
      · exact inv.2.2 b rest
  let Λ := Γ.ext (fun i => ℕ × BinaryRows (n i))
    (fun i a => ∃ u v, indices i = u ++ a.1 :: v ∧ J i u a.2)
  have payload : Poly Λ (fun i => i.2.1) := Poly.var
  have link : Λ.Le Δ (fun i => ⟨i.1, i.2.1.1, by
      obtain ⟨u,v,e,_⟩ := i.2.2
      rw [e]
      simp⟩) := Ctx.Le.refl.ext.cut payload.fst _
  have gd := hdegree.le link
  have dst := htarget.le link
  have localTrial : Feas Λ (fun i => ans i.1) (fun i => trial i.1 i.2.1.1 i.2.1.2) :=
    feasibility.extMono (fun _ _ ⟨u,v,eq,p⟩ => ⟨u,v,eq,p.1⟩)
  have localStep : Feas Λ (fun i => ans i.1) (fun i => step i.1 i.2.1.1 i.2.1.2) :=
    binaryNormalizeAttempt_feas hn.weaken hm.weaken (binaryFlags gd.toPoly gd.bd 1)
      hT.weaken ho.weaken hx.weaken dst localTrial
  exact binaryPass_feas J init ins states hi hs ht gd.toPoly localStep

end SubexponentialFiltration
