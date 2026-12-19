import SubexponentialFiltration.LiftShearCost

namespace SubexponentialFiltration

open QL QL.P01 PrimeFiltration OneField Matrix Module NumberField

/-- A failed plane call returns no form. Every returned form carries
the acceptance property in the supplied coordinates of a valid plane. -/
def certifiedPlaneAnswers {n : ℕ} {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    (θ : Basis (Fin n) ℚ F) (T : Fin n → Fin n → Fin n → ℚ) (A : ℚ) :
    AllowedAnswers (generalPlaneSig n) :=
  fun q out => ∀ H ∈ out, generalFormAccept T q.1 A q.2 H ∧
    ∃ U : LatData F (Fin 2), IsEncodingOf θ q.1 U.lat

theorem certifiedPlaneAnswers_small {Γ : Ctx} {n : Γ.ι → ℕ}
    {F : Γ.ι → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)] [∀ i, IsTotallyReal (F i)]
    {θ : ∀ i, Basis (Fin (n i)) ℚ (F i)}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ} {one : ∀ i, Fin (n i) → ℚ}
    {q : ∀ i, GeneralPlaneRequest (n i)} {A : Γ.ι → ℚ}
    (table : ∀ i, IsMultiplicationTable (θ i) (T i)) (unit : ∀ i, (θ i).equivFun.symm (one i) = 1)
    (B : ∀ i, Basis (Fin (n i)) ℤ (𝓞 (F i))) (hB : ∀ i j, (B i j : F i) = θ i j)
    (v₀ : ∀ i, Place (F i))
    (hn : PolyU Γ n) (hT : Poly Γ T) (ho : Poly Γ one) (hq : Poly Γ q) (hA : Poly Γ A) :
    Small Γ (fun i => Option (WrittenPlaneForm (n i))) (fun i => certifiedPlaneAnswers (θ i) (T i) (A i) (q i)) :=
  (generalForm_small table unit B hB v₀ hn hT ho hq.fst hA hq.snd).option

set_option maxHeartbeats 2000000 in
theorem certifiedShear_capacity {Γ : Ctx} {n : Γ.ι → ℕ}
    {F : Γ.ι → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)] [∀ i, IsTotallyReal (F i)]
    {θ : ∀ i, Basis (Fin (n i)) ℚ (F i)}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ} {one : ∀ i, Fin (n i) → ℚ} {A : Γ.ι → ℚ}
    (table : ∀ i, IsMultiplicationTable (θ i) (T i)) (unit : ∀ i, (θ i).equivFun.symm (one i) = 1)
    (B : ∀ i, Basis (Fin (n i)) ℤ (𝓞 (F i))) (hB : ∀ i j, (B i j : F i) = θ i j)
    (v₀ : ∀ i, Place (F i))
    (hn : PolyU Γ n) (hT : Poly Γ T) (ho : Poly Γ one) (hA : Poly Γ A) :
    ∃ power, ∀ i w a, certifiedPlaneAnswers (θ i) (T i) (A i) (tableWrittenFreePlane (T i) (one i) w,w.2.2) a →
      sizedPlaneAnswers (n i) power (Γ.sz i+1) w (shearReply a) := by
  let Δ := Γ.all fun i => WrittenShearQuery (n i)
  let w (i : Δ.ι) := i.2.1
  let q (i : Δ.ι) := (tableWrittenFreePlane (T i.1) (one i.1) (w i),(w i).2.2)
  have hw : Poly Δ w := Poly.var
  have hq : Poly Δ q := (tableWrittenFreePlane_poly hn.weaken hT.weaken ho.weaken hw).mk hw.snd.snd
  have small := certifiedPlaneAnswers_small (fun i : Δ.ι => table i.1) (fun i => unit i.1)
    (fun i => B i.1) (fun i => hB i.1) (fun i => v₀ i.1) hn.weaken hT.weaken ho.weaken hq hA.weaken
  let two : PolyU Δ (fun _ => 2) := Poly.un_const 2
  have zero : Poly Δ (fun i => (0 : WrittenPlaneForm (n i.1))) :=
    Poly.lam (PolyEnum.fin two) (Poly.lam (PolyEnum.fin two.weaken)
      (Poly.lam (PolyEnum.fin hn.weaken.weaken.weaken) (QL.Poly.const (0 : ℚ))))
  obtain ⟨p,hp,bound⟩ := small
  let z (i : Δ.ι) := (shearReply (n := n i.1) none)
  have hz : Poly Δ z := zero.inl
  have cap : PBd Δ (fun i => max (p i) (leafCount (z i))) := hp.max hz.leafCount
  obtain ⟨⟨c,d⟩, cd⟩ := cap.exists_lt
  refine ⟨c+d, fun i w a ha => ?_⟩
  let v : Δ.ι := ⟨i,w,trivial⟩
  have le : leafCount (shearReply a) ≤ max (p v) (leafCount (z v)) := by
    cases a with
    | none => exact le_max_right _ _
    | some H =>
      apply le_max_of_le_left
      have fit := bound v (some H) ha
      change 2 + leafCount H ≤ p v at fit
      change 1 + leafCount H ≤ p v
      omega
  have source : 2 ≤ Γ.sz i+1+1+leafCount w := by omega
  have eq : Δ.sz v + 1 ≤ Γ.sz i+1+1+leafCount w := by
    change Γ.sz i + leafCount w + 1 ≤ _
    omega
  exact le.trans ((cd v).le.trans (by
    change 2^c * (Δ.sz v+1)^d ≤ (Γ.sz i+1+1+leafCount w)^(c+d)
    rw [pow_add]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left source _) (Nat.pow_le_pow_left eq _)))

end SubexponentialFiltration
