import PrimeFiltration.SmoothTotientTowerBody
import PrimeFiltration.SmoothTotientTowerStepCost
import PrimeFiltration.SmoothTotientPlaneForwardCost
import QL.P01.Oracle.VegasFamily

namespace PrimeFiltration

open QL QL.P01 QL.RankTwo QL.Boot QL.Approx Matrix Module NumberField OneField
open scoped ENNReal

set_option maxHeartbeats 5200000 in
theorem smoothTowerBody_resources {Γ : Ctx} {p cap n m : Γ.ι → ℕ}
    [∀ i, NeZero (p i)] [∀ i, NeZero (m i)]
    (cs power : ℕ) {K : Γ.ι → Type} [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    [∀ i, IsCyclotomicExtension {p i} ℚ (K i)] {ζ : ∀ i, K i}
    {F L : ∀ i, IntermediateField ℚ (K i)} [∀ i, IsTotallyReal (F i)] [∀ i, IsTotallyReal (L i)]
    {α : ∀ i, Basis (Fin (n i+1)) ℚ (F i)} {β : ∀ i, Basis (Fin (m i)) ℚ (L i)}
    {T : ∀ i, Fin (m i) → Fin (m i) → Fin (m i) → ℚ}
    {V : ∀ i, Fin (n i+1) → Fin (n i+1) → Fin (n i+1) → ℚ}
    {E : ∀ i, Matrix (Fin (m i)) (Fin (n i+1)) ℚ}
    {one : ∀ i, Fin (m i) → ℚ} {unit : ∀ i, Fin (n i+1) → ℚ} {q : ∀ i, SmoothPlaneQuery (p i) (cap i) (m i)}
    (hz : ∀ i, IsPrimitiveRoot (ζ i) (p i)) (incl : ∀ i, F i ≤ L i)
    (BA : ∀ i, Basis (Fin (n i+1)) ℤ (𝓞 (F i))) (bA : ∀ i j, (BA i j : F i) = α i j)
    (BB : ∀ i, Basis (Fin (m i)) ℤ (𝓞 (L i))) (bB : ∀ i j, (BB i j : L i) = β i j)
    (short : ∀ i (v : Place (F i)) j, |v (α i j)| ≤ (p i : ℝ)) (degree : ∀ i, n i+1 ≤ p i)
    {D : ∀ i, Matrix (Fin ((hz i).powerBasis ℚ).dim) (Fin (n i+1)) ℚ}
    (cols : ∀ i j, (D i).col j = ((hz i).powerBasis ℚ).basis.equivFun ((BA i j : F i) : K i))
    (hOne : ∀ i, (β i).equivFun.symm (one i) = 1)
    (hUnit : ∀ i, (α i).equivFun.symm (unit i) = 1)
    (hT : ∀ i, IsMultiplicationTable (β i) (T i)) (hV : ∀ i, IsMultiplicationTable (α i) (V i))
    (hE : ∀ i j k, E i j k = (β i).repr (IntermediateField.inclusion (incl i) (α i k)) j)
    (v₀ : ∀ i, Place (F i))
    (large : ∀ i, 2 < p i)
    (bounded : ∀ i j (w : Place (L i)), |w (β i j)| ≤ (p i : ℝ))
    (replySize : ∀ i (q : SmoothPlaneQuery (p i) (cap i) (n i+1)) a,
      smoothPlaneCorrect (α i) q a →
      writtenPlaneAnswers (n i+1) power (writtenImprovementPlaneQuery q.1.1 q.1.2) a)
    (edge : ∀ i, letI : Algebra (F i) (L i) := (IntermediateField.inclusion (incl i)).toRingHom.toAlgebra
      finrank (F i) (L i) ≤ cap i)
    (hc : PolyU Γ cap) (hp : PolyU Γ p) (hn : PolyU Γ n) (hm : PolyU Γ m)
    (hDim : PolyU Γ fun i => ((hz i).powerBasis ℚ).dim)
    (hD : Poly Γ D) (pT : Poly Γ T) (pV : Poly Γ V) (pE : Poly Γ E)
    (ho : Poly Γ one) (hu : Poly Γ unit) (hq : Poly Γ fun i => (q i).1) :
    let out i := smoothTowerInput (T i) (V i) (E i) (one i) (unit i) (q i).1.1 (q i).1.2
    ∀ (ok : ∀ i, ParOk (primePowerCalibration (cap i) (p i) (n i+1), 2*(out i).1, 1)),
    Roomy Γ (fun i => 2*(out i).1) (fun i => (setting (ok i)).D) →
    let run i := smoothTowerBody (α := α i) (T i) (V i) (E i) (D i) (one i) (unit i) (q i)
    Feas Γ (fun i => (baseAns cs).add (smoothPlaneCorrect (p := p i) (cap := cap i) (α i))) run ∧
      ∃ B, PBd Γ B ∧ ∀ i, (run i).events ((QL.gaussian cs).add
        (smoothPlaneCorrect (p := p i) (cap := cap i) (α i))).laws ≤ (B i : ℝ≥0∞) := by
  classical
  intro out ok space body
  let δ i := 2*(out i).1
  let call i := primePowerCallTheta (cap i) (p i) (n i+1) (δ i) 1
  let pow i := primePowerCallTheta_pow (ok i)
  have control (i : Γ.ι) : primePowerTowerQuality (p i) (cap i) ≤ call i :=
    primePowerTowerQuality_le_callTheta (NeZero.pos (p i)) (Nat.succ_pos (n i)) (ok i)
  let scale (i : Γ.ι) : ℚ := primePowerTowerQuality (p i) (cap i)
  let code i := smoothTowerStep (p := p i) (cap := cap i) (α := α i) (T i) (V i) (E i) (D i)
    (one i) (unit i) (q i).1.1 (q i).1.2 (scale i)
  let f i := smoothPlaneForward (n := n i+1) (pow i) (control i)
  let Allowed i := (baseAns cs).add (writtenPlaneAnswers (n i+1) power)
  let Service i := (baseAns cs).add (smoothPlaneCorrect (p := p i) (cap := cap i) (α i))
  let AllowedQuery i := WrittenImprovementCalls (n := n i+1) ((n i+1)*p i) (call i)
    (periodSchedulerSamplingRank (n i+1) (δ i) (setting (ok i)).D)
  let laws i := Laws.on (smoothPlaneAllowed (p := p i) (cap := cap i) (α i) (pow i))
  have h := smoothTowerStep_resources cs power hz incl BA bA BB bB short degree cols
    hOne hUnit hT hV hE v₀ (fun i => (q i).2.1) edge hc hp hn hm hDim hD pT pV pE ho hu
    hq.fst hq.snd ok space
  have lo (i : Γ.ι) : 1 ≤ scale i := by
    change (1 : ℚ) ≤ (primePowerTowerQuality (p i) (cap i) : ℚ)
    exact_mod_cast (Nat.succ_le_of_lt (NeZero.pos (p i))).trans (primePowerTowerQuality_ge (p i) (cap i))
  have hi (i : Γ.ι) : scale i ≤ call i := by
    change (primePowerTowerQuality (p i) (cap i) : ℚ) ≤ (call i : ℚ)
    exact_mod_cast control i
  have spec (i : Γ.ι) (ans : AllowedAnswers (WrittenImprovementSig (n i+1))) :
      (code i).Abides ans (AllowedQuery i) (fun o =>
        ∃ a, o = some a ∧ smoothPlaneCorrect (β i) (q i) a) :=
    smoothTowerStep_abides (hz i) (large i) (incl i) (BA i) (bA i) (BB i) (bB i)
      (short i) (degree i) (bounded i) (D i) (cols i) (one i) (hOne i) (unit i) (hUnit i)
      (hT i) (hV i) (hE i) (v₀ i) (q i).1.1 (q i).2.1 (q i).1.2 (ok i) (edge i)
      (lo i) (hi i) (laws i) 0
      (fun s μ law => smoothPlaneAllowed_failure (α i) (pow i) s μ law) (by norm_num) ans
  have hn' := hn.un_succ
  have hOut : Poly Γ out := smoothTowerInput_poly hn' hm hq.fst hq.snd pT pV pE ho hu incl
    hT hV hE BB bB hOne (fun i => (q i).2.1)
  have relative (i : Γ.ι) : (out i).1 ≤ cap i :=
    (smoothTowerInput_spec (incl i) (hT i) (hV i) (hE i) (BA i) (bA i) (BB i)
      (bB i) (one i) (hOne i) (unit i) (hUnit i) (q i).1.1 (q i).2.1 (q i).1.2).1.trans_le (edge i)
  have hd : PolyU Γ fun i => (out i).1 := PolyU.of_bd hOut.sigma_fst (hc.bd.of_le relative)
  have hδ := (Poly.un_const 2).un_mul hd
  have settings := smoothSchedulerSetting_poly (primePowerCalibration_poly hc hp.toPoly hn')
    hδ (.const 1) ok space
  have hpCall : Poly Γ call := settings.2.2.2.toPoly.nat_div (.const 2)
  have text := smoothPlaneForward_feas (D := fun i => periodSchedulerSamplingRank (n i+1) (δ i) (setting (ok i)).D)
    cs power pow control replySize hpCall
  have sub : Feas Γ Service (fun i => (code i).subst (f i)) :=
    h.1.subst_asked (h := f) (text.le (Ctx.Le.query_mono fun i r o => (spec i (Allowed i)).asks r o))
      (fun i r o => smoothPlaneForward_written_sure (α i) (pow i) (control i) (replySize i) r ((spec i (Allowed i)).asks r o))
      (fun i r o => smoothPlaneForward_event (pow i) (control i) r ((spec i (Allowed i)).asks r o))
  let run i := ((code i).subst (f i)).bind (fun o => pure (o.getD (.inr 0)))
  have eq i : run i = smoothTowerBody (α := α i) (T i) (V i) (E i) (D i) (one i) (unit i) (q i) := by
    dsimp only [smoothTowerBody,run]
    rw [dite_eq_left (ok i)]
  have feas : Feas Γ Service run := by
    apply sub.bind
    apply Feas.pure
    exact Poly.option_getD Poly.var ((Poly.lam (PolyEnum.fin hm.weaken) (QL.Poly.const (0 : ℚ))).inr)
  obtain ⟨B,hB,time⟩ := h.2
  refine ⟨feas.congr eq,B,hB,?_⟩
  intro i
  change (smoothTowerBody (α := α i) (T i) (V i) (E i) (D i) (one i) (unit i) (q i)).events _ ≤ _
  rw [← eq i]
  let L := ((QL.gaussian cs).add (smoothPlaneCorrect (p := p i) (cap := cap i) (α i))).laws
  have bound := smoothPlaneForward_events (cs := cs) (α i) (pow i) (control i) (spec i ⊤).asks
  have event := Alg.wp_bind_le (r' := 0) (L.good 1) (bound.trans (time i))
    (k := fun (o : Option (WrittenPlaneReply (m i))) => pure (o.getD (.inr 0))) (fun _ _ => le_rfl)
  rwa [add_zero] at event

set_option maxHeartbeats 5200000 in
theorem smoothTowerBody_vegas {Γ : Ctx} {p cap n m : Γ.ι → ℕ}
    [∀ i, NeZero (p i)] [∀ i, NeZero (m i)]
    (cs power : ℕ) {K : Γ.ι → Type} [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    [∀ i, IsCyclotomicExtension {p i} ℚ (K i)] {ζ : ∀ i, K i}
    {F L : ∀ i, IntermediateField ℚ (K i)} [∀ i, IsTotallyReal (F i)] [∀ i, IsTotallyReal (L i)]
    {α : ∀ i, Basis (Fin (n i+1)) ℚ (F i)} {β : ∀ i, Basis (Fin (m i)) ℚ (L i)}
    {T : ∀ i, Fin (m i) → Fin (m i) → Fin (m i) → ℚ}
    {V : ∀ i, Fin (n i+1) → Fin (n i+1) → Fin (n i+1) → ℚ}
    {E : ∀ i, Matrix (Fin (m i)) (Fin (n i+1)) ℚ}
    {one : ∀ i, Fin (m i) → ℚ} {unit : ∀ i, Fin (n i+1) → ℚ} {q : ∀ i, SmoothPlaneQuery (p i) (cap i) (m i)}
    (hz : ∀ i, IsPrimitiveRoot (ζ i) (p i)) (incl : ∀ i, F i ≤ L i)
    (BA : ∀ i, Basis (Fin (n i+1)) ℤ (𝓞 (F i))) (bA : ∀ i j, (BA i j : F i) = α i j)
    (BB : ∀ i, Basis (Fin (m i)) ℤ (𝓞 (L i))) (bB : ∀ i j, (BB i j : L i) = β i j)
    (short : ∀ i (v : Place (F i)) j, |v (α i j)| ≤ (p i : ℝ)) (degree : ∀ i, n i+1 ≤ p i)
    {D : ∀ i, Matrix (Fin ((hz i).powerBasis ℚ).dim) (Fin (n i+1)) ℚ}
    (cols : ∀ i j, (D i).col j = ((hz i).powerBasis ℚ).basis.equivFun ((BA i j : F i) : K i))
    (hOne : ∀ i, (β i).equivFun.symm (one i) = 1)
    (hUnit : ∀ i, (α i).equivFun.symm (unit i) = 1)
    (hT : ∀ i, IsMultiplicationTable (β i) (T i)) (hV : ∀ i, IsMultiplicationTable (α i) (V i))
    (hE : ∀ i j k, E i j k = (β i).repr (IntermediateField.inclusion (incl i) (α i k)) j)
    (v₀ : ∀ i, Place (F i))
    (large : ∀ i, 2 < p i)
    (bounded : ∀ i j (w : Place (L i)), |w (β i j)| ≤ (p i : ℝ))
    (replySize : ∀ i (q : SmoothPlaneQuery (p i) (cap i) (n i+1)) a,
      smoothPlaneCorrect (α i) q a →
      writtenPlaneAnswers (n i+1) power (writtenImprovementPlaneQuery q.1.1 q.1.2) a)
    (edge : ∀ i, letI : Algebra (F i) (L i) := (IntermediateField.inclusion (incl i)).toRingHom.toAlgebra
      finrank (F i) (L i) ≤ cap i)
    (hc : PolyU Γ cap) (hp : PolyU Γ p) (hn : PolyU Γ n) (hm : PolyU Γ m)
    (hDim : PolyU Γ fun i => ((hz i).powerBasis ℚ).dim)
    (hD : Poly Γ D) (pT : Poly Γ T) (pV : Poly Γ V) (pE : Poly Γ E)
    (ho : Poly Γ one) (hu : Poly Γ unit) (hq : Poly Γ fun i => (q i).1) :
    let out i := smoothTowerInput (T i) (V i) (E i) (one i) (unit i) (q i).1.1 (q i).1.2
    ∀ (ok : ∀ i, ParOk (primePowerCalibration (cap i) (p i) (n i+1), 2*(out i).1, 1)),
    Roomy Γ (fun i => 2*(out i).1) (fun i => (setting (ok i)).D) →
    Vegas Γ (fun i => (QL.gaussian cs).add (smoothPlaneCorrect (α i)))
      (fun i => smoothTowerBody (α := α i) (T i) (V i) (E i) (D i) (one i) (unit i) (q i))
      (fun i => smoothPlaneCorrect (β i) (q i)) 1 := by
  intro out ok space
  obtain ⟨feas,cost⟩ := smoothTowerBody_resources cs power hz incl BA bA BB bB short degree cols
    hOne hUnit hT hV hE v₀ large bounded replySize edge hc hp hn hm hDim hD pT pV pE ho hu hq ok space
  refine feas.vegas (fun i => ?_) cost
  exact smoothTowerBody_sure (hz i) (large i) (incl i) (BA i) (bA i) (BB i) (bB i)
    (short i) (degree i) (bounded i) (D i) (cols i) (one i) (hOne i) (unit i) (hUnit i)
    (hT i) (hV i) (hE i) (v₀ i) (q i) (baseAns cs) (edge i)


set_option maxHeartbeats 2700000 in
/-- The child input scale and the Gaussian dimension are fixed by the
child scheduler's parameters, independent of the parent precision. -/
theorem smoothTowerBody_asks {p cap n m : ℕ} [NeZero p] [NeZero m] {K : Type}
    [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K] {ζ : K}
    {F L : IntermediateField ℚ K} [IsTotallyReal F] [IsTotallyReal L]
    [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]
    {α : Basis (Fin (n+1)) ℚ F} {β : Basis (Fin m) ℚ L}
    {T : Fin m → Fin m → Fin m → ℚ} {V : Fin (n+1) → Fin (n+1) → Fin (n+1) → ℚ}
    {E : Matrix (Fin m) (Fin (n+1)) ℚ}
    (hz : IsPrimitiveRoot ζ p) (hp : 2 < p) (incl : F ≤ L)
    (BA : Basis (Fin (n+1)) ℤ (𝓞 F)) (bA : ∀ i, (BA i : F) = α i)
    (BB : Basis (Fin m) ℤ (𝓞 L)) (bB : ∀ i, (BB i : L) = β i)
    (short : ∀ (v : Place F) j, |v (α j)| ≤ (p : ℝ)) (degree : n+1 ≤ p)
    (bounded : ∀ j (w : Place L), |w (β j)| ≤ (p : ℝ))
    (D₀ : Matrix (Fin (hz.powerBasis ℚ).dim) (Fin (n+1)) ℚ)
    (cols : ∀ i, D₀.col i = (hz.powerBasis ℚ).basis.equivFun ((BA i : F) : K))
    (one : Fin m → ℚ) (hOne : β.equivFun.symm one = 1)
    (oneChild : Fin (n+1) → ℚ) (hChild : α.equivFun.symm oneChild = 1)
    (hT : IsMultiplicationTable β T) (hV : IsMultiplicationTable α V)
    (hE : ∀ i j, E i j = β.repr (IntermediateField.inclusion incl (α j)) i)
    (v₀ : Place F) (q : SmoothPlaneQuery p cap m) (ans : AllowedAnswers SamplingAndCoins) :
    letI : Algebra F L := (IntermediateField.inclusion incl).toRingHom.toAlgebra
    let out := smoothTowerInput T V E one oneChild q.1.1 q.1.2
    ∀ (ok : ParOk (primePowerCalibration cap p (n+1), 2*out.1, 1)),
    finrank F L ≤ cap →
    let D := periodSchedulerSamplingRank (n+1) (2*out.1) (setting ok).D
    (smoothTowerBody (α := α) T V E D₀ one oneChild q).Asks
      (ans.add (smoothPlaneCorrect α))
      (Sum.elim (OnInstance D) fun r => r.1.1 = primePowerCallTheta cap p (n+1) (2*out.1) 1) := by
  classical
  intro out ok step D
  let Θ := primePowerCallTheta cap p (n+1) (2*out.1) 1
  have high : primePowerTowerQuality p cap ≤ Θ :=
    primePowerTowerQuality_le_callTheta (NeZero.pos p) (Nat.succ_pos n) ok
  have low : (1 : ℚ) ≤ primePowerTowerQuality p cap := by
    exact_mod_cast (Nat.succ_le_of_lt (NeZero.pos p)).trans (primePowerTowerQuality_ge p cap)
  let law := smoothPlaneAllowed (p := p) (cap := cap) α (primePowerCallTheta_pow ok)
  let service := (ans.add (smoothPlaneCorrect (p := p) (cap := cap) α))
  have spec := smoothTowerStep_abides hz hp incl BA bA BB bB short degree bounded D₀ cols one hOne
    oneChild hChild hT hV hE v₀ q.1.1 q.2.1 q.1.2 ok step low (by exact_mod_cast high)
    (.on law) 0 (fun t μ dom => smoothPlaneAllowed_failure α (primePowerCallTheta_pow ok) t μ dom)
    (by norm_num) (ans.add law)
  unfold smoothTowerBody
  rw [dite_eq_left (show ParOk (primePowerCalibration cap p (n+1),
    2*(smoothTowerInput T V E one oneChild q.1.1 q.1.2).1, 1) from ok)]
  have moved := Alg.Asks.subst_asked (h := smoothPlaneForward (primePowerCallTheta_pow ok) high)
    (ans' := service) (ok' := Sum.elim (OnInstance D) fun r => r.1.1 = Θ)
    (fun r o => smoothPlaneForward_sure α (primePowerCallTheta_pow ok) high ans r (spec.asks r o))
    (fun r o => smoothPlaneForward_asks (primePowerCallTheta_pow ok) high service r (spec.asks r o))
  exact moved.bind (fun _ _ => Alg.Asks.pure)

end PrimeFiltration
