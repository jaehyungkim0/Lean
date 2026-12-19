import PrimeFiltration.SmoothTotientPlaneOracle
import PrimeFiltration.SmoothTotientTowerChildReplyCost
import PrimeFiltration.SmoothTotientSchedulerEventBudget

namespace PrimeFiltration

open QL QL.P01 QL.RankTwo QL.Boot QL.Approx Matrix Module NumberField OneField
open scoped ENNReal

set_option maxHeartbeats 3400000 in
theorem smoothTowerStep_resources {Γ : Ctx} {p cap n m Θ : Γ.ι → ℕ}
    [∀ i, NeZero (p i)] [∀ i, NeZero (m i)]
    (cs power : ℕ) {K : Γ.ι → Type} [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    [∀ i, IsCyclotomicExtension {p i} ℚ (K i)] {ζ : ∀ i, K i}
    {F L : ∀ i, IntermediateField ℚ (K i)} [∀ i, IsTotallyReal (F i)] [∀ i, IsTotallyReal (L i)]
    {α : ∀ i, Basis (Fin (n i+1)) ℚ (F i)} {β : ∀ i, Basis (Fin (m i)) ℚ (L i)}
    {T : ∀ i, Fin (m i) → Fin (m i) → Fin (m i) → ℚ}
    {V : ∀ i, Fin (n i+1) → Fin (n i+1) → Fin (n i+1) → ℚ}
    {E : ∀ i, Matrix (Fin (m i)) (Fin (n i+1)) ℚ}
    {one : ∀ i, Fin (m i) → ℚ} {unit : ∀ i, Fin (n i+1) → ℚ} {t : ∀ i, Fin (m i) → ℚ}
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
    (v₀ : ∀ i, Place (F i)) (pow : ∀ i, IsPow2 (Θ i : ℚ))
    (edge : ∀ i, letI : Algebra (F i) (L i) := (IntermediateField.inclusion (incl i)).toRingHom.toAlgebra
      finrank (F i) (L i) ≤ cap i)
    (hc : PolyU Γ cap) (hp : PolyU Γ p) (hn : PolyU Γ n) (hm : PolyU Γ m)
    (hDim : PolyU Γ fun i => ((hz i).powerBasis ℚ).dim)
    (hD : Poly Γ D) (pT : Poly Γ T) (pV : Poly Γ V) (pE : Poly Γ E)
    (ho : Poly Γ one) (hu : Poly Γ unit) (hΘ : Poly Γ Θ) (ht : Poly Γ t) :
    let out i := smoothTowerInput (T i) (V i) (E i) (one i) (unit i) (Θ i) (t i)
    ∀ (ok : ∀ i, ParOk (primePowerCalibration (cap i) (p i) (n i+1), 2*(out i).1, 1)),
    Roomy Γ (fun i => 2*(out i).1) (fun i => (setting (ok i)).D) →
    let _call i := primePowerCallTheta (cap i) (p i) (n i+1) (2*(out i).1) 1
    let law i := Laws.on (smoothPlaneAllowed (p := p i) (cap := cap i) (α i) (primePowerCallTheta_pow (ok i)))
    let code i := smoothTowerStep (α := α i) (p := p i) (cap := cap i) (T i) (V i) (E i) (D i)
      (one i) (unit i) (Θ i) (t i) (primePowerTowerQuality (p i) (cap i) : ℚ)
    (Feas Γ (fun i => (baseAns cs).add (writtenPlaneAnswers (n i+1) power)) code) ∧
      ∃ B, PBd Γ B ∧ ∀ i, (code i).events (gauss.add (law i)) ≤ (B i : ℝ≥0∞) := by
  classical
  intro out ok space call law code
  let δ i := 2*(out i).1
  let quality (i : Γ.ι) : ℚ := primePowerTowerQuality (p i) (cap i)
  have spec (i : Γ.ι) := smoothTowerInput_spec (incl i) (hT i) (hV i) (hE i) (BA i) (bA i) (BB i)
    (bB i) (one i) (hOne i) (unit i) (hUnit i) (Θ i) (pow i) (t i)
  have valid (i : Γ.ι) : ∃ U : LatData (F i) (Fin (δ i)), IsEncodingOf (α i) (out i).2.2.2 U.lat := by
    obtain ⟨_,_,_,_,U,_,enc⟩ := spec i
    exact ⟨U,enc⟩
  let U i := (valid i).choose
  have enc (i : Γ.ι) := (valid i).choose_spec
  have rank (i : Γ.ι) : (out i).1 ≤ cap i := (spec i).1.trans_le (edge i)
  have hn' := hn.un_succ
  have pOut : Poly Γ out := smoothTowerInput_poly hn' hm hΘ ht pT pV pE ho hu incl hT hV hE BB bB hOne pow
  have pd : PolyU Γ fun i => (out i).1 := PolyU.of_bd pOut.sigma_fst (hc.bd.of_le rank)
  have pδ := (Poly.un_const 2).un_mul pd
  have pQuality : Poly Γ quality := by
    have hpow := (Poly.un_const 352).un_mul (hc.un_pow 2)
    exact ((((QL.Poly.const (2^224 : ℕ)).nat_mul (hp.toPoly.nat_pow (Poly.un_const 64))).nat_mul
      ((QL.Poly.const 2).nat_pow hpow))).rat_natCast
  have hi (i : Γ.ι) : quality i ≤ call i := by
    change (primePowerTowerQuality (p i) (cap i) : ℚ) ≤ (call i : ℚ)
    exact_mod_cast primePowerTowerQuality_le_callTheta (NeZero.pos (p i)) (Nat.succ_pos (n i)) (ok i)
  have lo (i : Γ.ι) : 1 ≤ quality i := by
    change (1 : ℚ) ≤ (primePowerTowerQuality (p i) (cap i) : ℚ)
    exact_mod_cast (Nat.succ_le_of_lt (NeZero.pos (p i))).trans (primePowerTowerQuality_ge (p i) (cap i))
  have plane (i : Γ.ι) (s : Fin (n i+1) → ℚ) μ (h : μ ∈ law i (writtenImprovementPlaneQuery (call i) s)) :=
    smoothPlaneAllowed_failure (α i) (primePowerCallTheta_pow (ok i)) s μ h
  let child i := smoothTowerChildReply (ok i) (U i) (out i).2.2.2 (enc i) (D i) (unit i) (T i) (V i) (E i)
    ((Θ i ^ 4 : ℕ) : ℚ) (out i).2.1 (out i).2.2.1 (quality i)
  have eq i : child i = code i := by
    dsimp only [code, smoothTowerStep]
    rw [dite_eq_left (ok i), dite_eq_left (valid i)]
  refine ⟨(smoothTowerChildReply_feas cs power hz BA bA cols short degree hV hUnit enc v₀ ok space
    hc hp hn hm pd hD hDim pV hu pOut.sigma_snd.snd.snd pQuality pT pE
    ((hΘ.nat_pow (Poly.un_const 4)).rat_natCast) pOut.sigma_snd.fst pOut.sigma_snd.snd.fst
    lo hi plane (fun _ => by norm_num)).congr eq, ?_⟩
  obtain ⟨B,hB,bound⟩ := smoothSchedulerRun_events_bounded hz BA bA cols short degree hV hUnit
    enc v₀ ok space hc hp hn pδ (.const 1) pV pOut.sigma_snd.snd.snd lo hi plane (fun _ => by norm_num)
  refine ⟨B,hB,fun i => ?_⟩
  rw [← eq i]
  unfold child smoothTowerChildReply
  refine le_trans (Alg.wp_bind_le (r' := 0) ((gauss.add (law i)).good 1) (bound i) ?_) ?_
  · intro _ _
    simp only [Alg.wp_step, Pi.zero_apply]
    rfl
  · rw [add_zero]

end PrimeFiltration
