import PrimeFiltration.SmoothTotientFiltrationOracleResources
import PrimeFiltration.SmoothTotientPlaneForwardCost

namespace PrimeFiltration

open QL QL.P01 QL.Shape QL.Approx QL.Boot Matrix Module NumberField OneField
open scoped ENNReal

private theorem feasibleSubstitution {Γ : Ctx} {S S' : Γ.ι → Interface}
    [∀ i, InterfaceCode (S i)] [∀ i, InterfaceCode (S' i)] {β : Γ.ι → Type}
    [∀ i, Enc (β i)] {ans : ∀ i, AllowedAnswers (S i)} {ans' : ∀ i, AllowedAnswers (S' i)}
    {t : ∀ i, Alg (S i) (β i)} {P : ∀ i, (S i).Query → Prop}
    {h : ∀ i, ∀ q : (S i).Query, Alg (S' i) ((S i).Answer q)} (ht : Feas Γ ans t)
    (hh : Feas (Γ.query S P) (fun p => ans' p.1) fun p => h p.1 p.2.1)
    (reaches : ∀ i, (t i).Asks (ans i) (P i))
    (sure : ∀ i q, P i q → (h i q).Sure (ans' i) (ans i q))
    (event : ∀ i q, P i q → (h i q).Event) :
    Feas Γ ans' fun i => (t i).subst (h i) :=
  ht.subst_asked (hh.le (Ctx.Le.query_mono (Γ := Γ) (S := S) reaches))
    (fun i q o => sure i q (reaches i q o)) (fun i q o => event i q (reaches i q o))

/-- Forward the plane requests of exact filtration to its real field's tower. -/
noncomputable def smoothFiltrationForward {p cap n δ : ℕ} [NeZero p]
    {K : Type} [Field K] [NumberField K] {F : IntermediateField ℚ K} [IsTotallyReal F]
    [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]
    (h : ParOk (primePowerCalibration cap p (n+1), δ, periodExactTolerance (n+1)))
    (θ : Basis (Fin (n+1)) ℚ F) (T : Fin (n+1) → Fin (n+1) → Fin (n+1) → ℚ)
    {e : ℕ} (C : Matrix (Fin e) (Fin (n+1)) ℤ) (x : WrittenLattice (n+1) δ) :
    Alg (SamplingAndCoins ⊞ smoothPlaneSig p cap (n+1)) (List (List (List ℤ))) :=
  (smoothHigherRankOracleFiltration h θ T C (primePowerTowerQuality p cap) x).subst
    (smoothPlaneForward (primePowerCallTheta_pow h)
      (primePowerTowerQuality_le_callTheta (NeZero.pos p) (Nat.succ_pos n) h))

set_option maxHeartbeats 3200000 in
theorem smoothFiltrationForward_abides {p cap n δ : ℕ} [NeZero p] {K : Type}
    [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K] {ζ : K}
    {F : IntermediateField ℚ K} [IsTotallyReal F] [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]
    (ok : ParOk (primePowerCalibration cap p (n+1), δ, periodExactTolerance (n+1)))
    (hz : IsPrimitiveRoot ζ p) (B : Basis (Fin (n+1)) ℤ (𝓞 F))
    (C : Matrix (Fin (hz.powerBasis ℚ).dim) (Fin (n+1)) ℤ)
    (cols : ∀ j, ∑ k, (C k j : K) * ζ^k.val = ((B j : F) : K))
    (short : ∀ (v : Place F) j, |v (B j : F)| ≤ (p : ℝ)) (degree : n+1 ≤ p)
    {T : Fin (n+1) → Fin (n+1) → Fin (n+1) → ℚ}
    (hT : IsMultiplicationTable (B.localizationLocalization ℚ (nonZeroDivisors ℤ) F) T)
    (U : LatData F (Fin δ)) (x : WrittenLattice (n+1) δ)
    (enc : IsEncodingOf (B.localizationLocalization ℚ (nonZeroDivisors ℤ) F) x U.lat)
    (v₀ : Place F) (ans : AllowedAnswers SamplingAndCoins) :
    let θ := B.localizationLocalization ℚ (nonZeroDivisors ℤ) F
    (smoothFiltrationForward ok θ T C x).Abides (ans.add (smoothPlaneCorrect θ))
      (Sum.elim (OnInstance (periodSchedulerSamplingRank (n+1) δ (setting ok).D))
        fun q => q.1.1 = primePowerCallTheta cap p (n+1) δ (periodExactTolerance (n+1)))
      (IsFiltrationOver θ x U.lat) := by
  intro θ
  let pow := primePowerCallTheta_pow ok
  have quality := primePowerTowerQuality_le_callTheta (NeZero.pos p) (Nat.succ_pos n) ok
  have lo : (1 : ℚ) ≤ primePowerTowerQuality p cap := by
    exact_mod_cast (Nat.succ_le_of_lt (NeZero.pos p)).trans (primePowerTowerQuality_ge p cap)
  let allowed := smoothPlaneAllowed (p := p) (cap := cap) θ pow
  have spec := smoothHigherRankOracleFiltration_abides ok hz B C cols short degree hT U x enc v₀
    lo (by exact_mod_cast quality) (.on allowed) 0
    (fun t μ law => smoothPlaneAllowed_failure θ pow t μ law) (by norm_num) (ans.add allowed)
  let forward := smoothPlaneForward (n := n+1) pow quality
  have sound q h := smoothPlaneForward_sure θ pow quality ans q (spec.asks q h)
  exact ⟨spec.sure.subst_asked (h := forward) sound,
    Alg.Asks.subst_asked (h := forward) sound
      (fun q h => smoothPlaneForward_asks pow quality _ q (spec.asks q h))⟩

set_option maxRecDepth 2000 in
set_option maxHeartbeats 6500000 in
theorem smoothFiltrationForward_resources {Γ : Ctx} {cap p n δ : Γ.ι → ℕ} [∀ i, NeZero (p i)]
    (cs power : ℕ) {K : Γ.ι → Type} [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    [∀ i, IsCyclotomicExtension {p i} ℚ (K i)] {ζ : ∀ i, K i}
    {F : ∀ i, IntermediateField ℚ (K i)} [∀ i, IsTotallyReal (F i)]
    {U : ∀ i, LatData (F i) (Fin (δ i))} {x : ∀ i, WrittenLattice (n i+1) (δ i)}
    (hz : ∀ i, IsPrimitiveRoot (ζ i) (p i))
    (B : ∀ i, Basis (Fin (n i+1)) ℤ (𝓞 (F i)))
    {C : ∀ i, Matrix (Fin ((hz i).powerBasis ℚ).dim) (Fin (n i+1)) ℤ}
    (cols : ∀ i j, ∑ k, (C i k j : K i) * (ζ i)^k.val = ((B i j : F i) : K i))
    (short : ∀ i (v : Place (F i)) j, |v (B i j : F i)| ≤ (p i : ℝ))
    (degree : ∀ i, n i+1 ≤ p i)
    {T : ∀ i, Fin (n i+1) → Fin (n i+1) → Fin (n i+1) → ℚ}
    (hT : ∀ i, IsMultiplicationTable ((B i).localizationLocalization ℚ (nonZeroDivisors ℤ) (F i)) (T i))
    (enc : ∀ i, IsEncodingOf ((B i).localizationLocalization ℚ (nonZeroDivisors ℤ) (F i)) (x i) (U i).lat)
    (v₀ : ∀ i, Place (F i))
    (ok : ∀ i, ParOk (primePowerCalibration (cap i) (p i) (n i+1), δ i, periodExactTolerance (n i+1)))
    (space : Roomy Γ δ fun i => (setting (ok i)).D)
    (hc : PolyU Γ cap) (hp : PolyU Γ p) (hn : PolyU Γ n) (hδ : PolyU Γ δ)
    (large : ∀ i, 2 ≤ p i)
    (matrixRoom : PBd Γ fun i => (leastCyclotomicSplitPrime (p i))^(δ i*δ i))
    (hC : Poly Γ C) (hDim : PolyU Γ fun i => ((hz i).powerBasis ℚ).dim)
    (hTable : Poly Γ T) (hx : Poly Γ x) :
    let θ i := (B i).localizationLocalization ℚ (nonZeroDivisors ℤ) (F i)
    let service i := smoothPlaneCorrect (p := p i) (cap := cap i) (θ i)
    (∀ i (q : SmoothPlaneQuery (p i) (cap i) (n i+1)) a, service i q a →
      writtenPlaneAnswers (n i+1) power (writtenImprovementPlaneQuery q.1.1 q.1.2) a) →
    let run i := smoothFiltrationForward (ok i) (θ i) (T i) (C i) (x i)
    (Feas Γ (fun i => (baseAns cs).add (service i)) run) ∧
      (∀ i, (run i).Abides ((baseAns cs).add (service i))
        (Sum.elim (OnInstance (periodSchedulerSamplingRank (n i+1) (δ i) (setting (ok i)).D))
          fun r => r.1.1 = primePowerCallTheta (cap i) (p i) (n i+1) (δ i) (periodExactTolerance (n i+1)))
        (IsFiltrationOver (θ i) (x i) (U i).lat)) ∧
      ∃ E, PBd Γ E ∧ ∀ i, (run i).events ((QL.gaussian cs).add (service i)).laws ≤ (E i : ℝ≥0∞) := by
  intro θ service size run
  let η i := periodExactTolerance (n i+1)
  let Θ i := primePowerCallTheta (cap i) (p i) (n i+1) (δ i) (η i)
  let pow i := primePowerCallTheta_pow (ok i)
  let D i := periodSchedulerSamplingRank (n i+1) (δ i) (setting (ok i)).D
  let scale (i : Γ.ι) : ℚ := primePowerTowerQuality (p i) (cap i)
  have scale_nat i : primePowerTowerQuality (p i) (cap i) ≤ Θ i :=
    primePowerTowerQuality_le_callTheta (NeZero.pos (p i)) (Nat.succ_pos (n i)) (ok i)
  have hi (i : Γ.ι) : scale i ≤ Θ i := by
    change (primePowerTowerQuality (p i) (cap i) : ℚ) ≤ (Θ i : ℚ)
    exact_mod_cast scale_nat i
  have lo (i : Γ.ι) : 1 ≤ scale i := by
    change (1 : ℚ) ≤ (primePowerTowerQuality (p i) (cap i) : ℚ)
    exact_mod_cast (Nat.succ_le_of_lt (NeZero.pos (p i))).trans (primePowerTowerQuality_ge (p i) (cap i))
  let allowed i := smoothPlaneAllowed (p := p i) (cap := cap i) (θ i) (pow i)
  let law i := Laws.on (allowed i)
  let code i := smoothHigherRankOracleFiltration (ok i) (θ i) (T i) (C i) (scale i) (x i)
  let forward i := smoothPlaneForward (n := n i+1) (pow i) (scale_nat i)
  let written i := (baseAns cs).add (writtenPlaneAnswers (n i+1) power)
  have plane i t μ (h : μ ∈ law i (writtenImprovementPlaneQuery (Θ i) t)) :=
    smoothPlaneAllowed_failure (θ i) (pow i) t μ h
  have spec (i : Γ.ι) (ans : AllowedAnswers (WrittenImprovementSig (n i+1))) :
      (code i).Abides ans (WrittenImprovementCalls ((n i+1)*p i) (Θ i) (D i))
        (IsFiltrationOver (θ i) (x i) (U i).lat) := smoothHigherRankOracleFiltration_abides (ok i) (hz i) (B i) (C i) (cols i)
    (short i) (degree i) (hT i) (U i) (x i) (enc i) (v₀ i)
    (lo i) (hi i) (law i) 0 (plane i) (by norm_num) ans
  have exp := (Poly.un_const 352).un_mul (hc.un_pow 2)
  have hScale : Poly Γ scale := (((QL.Poly.const (2^224 : ℕ)).nat_mul
    (hp.toPoly.nat_pow (Poly.un_const 64))).nat_mul ((QL.Poly.const 2).nat_pow exp)).rat_natCast
  obtain ⟨feas,E,hE,events⟩ := smoothHigherRankOracleFiltration_resources (Γ := Γ)
    (p := p) (cap := cap) (n := n) (δ := δ) (K := K) (F := F) (U := U) (x := x)
    (planeScale := scale) (laws := law) (failure := fun _ => 0)
    cs power hz B cols short degree hT enc v₀ ok space hc hp hn hδ large matrixRoom hC hDim
    hTable hx hScale lo hi plane (fun _ => by norm_num)
  have hη : Poly Γ η := (QL.Poly.const (1 : ℚ)).rat_div ((QL.Poly.const (4 : ℚ)).rat_mul hn.un_succ.toPoly.rat_natCast)
  have hΘ : Poly Γ Θ := (smoothSchedulerSetting_poly (primePowerCalibration_poly hc hp.toPoly hn.un_succ)
    hδ hη ok space).2.2.2.toPoly.nat_div (.const 2)
  have text := smoothPlaneForward_feas (Γ := Γ) (p := p) (cap := cap) (n := fun i => n i+1)
    (K := K) (F := F) (θ := θ) (Θ := Θ) (D := D) cs power pow scale_nat size hΘ
  let out i := (baseAns cs).add (service i)
  change Feas Γ written code at feas
  have reached (i : Γ.ι) (r : (WrittenImprovementSig (n i+1)).Query) (o : (code i).Asked (written i) r) :
      WrittenImprovementCalls ((n i+1)*p i) (Θ i) (D i) r := (spec i (written i)).asks r o
  let S i := WrittenImprovementSig (n i+1)
  let domain (i : Γ.ι) : (S i).Query → Prop := WrittenImprovementCalls ((n i+1)*p i) (Θ i) (D i)
  let Valid := Γ.query S domain
  have adapter : Feas Valid (fun s => out s.1) (fun s => forward s.1 s.2.1) := text
  have sound (i : Γ.ι) (r : (S i).Query) (valid : domain i r) :
      (forward i r).Sure (out i) (written i r) :=
    smoothPlaneForward_written_sure (p := p i) (cap := cap i) (Θ := Θ i) (D := D i)
      (cs := cs) (power := power) (θ i) (pow i) (scale_nat i) (size i) r valid
  have oneEvent (i : Γ.ι) (r : (S i).Query) (valid : domain i r) :
      (forward i r).Event := smoothPlaneForward_event (p := p i) (cap := cap i) (Θ := Θ i)
        (D := D i) (pow i) (scale_nat i) r valid
  have done : Feas Γ out (fun i => (code i).subst (forward i)) :=
    feasibleSubstitution (Γ := Γ) (S := S)
      (S' := fun i => SamplingAndCoins ⊞ smoothPlaneSig (p i) (cap i) (n i+1))
      (P := domain) (h := forward) feas adapter reached sound oneEvent
  refine ⟨done,?_,E,hE,fun i => (smoothPlaneForward_events (cs := cs) (code := code i) (θ i) (pow i) (scale_nat i)
    (spec i ⊤).asks).trans (events i)⟩
  intro i
  exact smoothFiltrationForward_abides (ok i) (hz i) (B i) (C i) (cols i) (short i)
    (degree i) (hT i) (U i) (x i) (enc i) (v₀ i) (baseAns cs)

end PrimeFiltration
