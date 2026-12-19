import PrimeFiltration.SmoothTotientSchedulerRun
import PrimeFiltration.SmoothTotientTowerResolve
import PrimeFiltration.PeriodTowerTerminalForm

namespace PrimeFiltration

open QL QL.P01 QL.Shape QL.Approx QL.Boot Module NumberField Matrix OneField
open scoped MatrixOrder

variable {p cap n : ℕ} [NeZero p] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    [IsTotallyReal F] [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]

open QL.RankTwo
variable {m d : ℕ} {L : IntermediateField ℚ K} [IsTotallyReal L]
  {α : Basis (Fin (n+1)) ℚ F} {β : Basis (Fin m) ℚ L}
  {T : Fin m → Fin m → Fin m → ℚ} {V : Fin (n+1) → Fin (n+1) → Fin (n+1) → ℚ}
  {E : Matrix (Fin m) (Fin (n+1)) ℚ}

/-- Run the child scheduler at tolerance one and read either its written
line reply or its written integral form reply. -/
noncomputable def smoothTowerChildReply
    (h : ParOk (primePowerCalibration cap p (n+1), 2*d, 1))
    (U : LatData F (Fin (2*d))) (lattice : WrittenLattice (n+1) (2*d))
    (enc : IsEncodingOf α lattice U.lat) {e : ℕ} (D₀ : Matrix (Fin e) (Fin (n+1)) ℚ)
    (one : Fin (n+1) → ℚ)
    (T : Fin m → Fin m → Fin m → ℚ) (V : Fin (n+1) → Fin (n+1) → Fin (n+1) → ℚ)
    (E : Matrix (Fin m) (Fin (n+1)) ℚ) (x : ℚ) (ids : Fin d → Fin m)
    (R : Matrix (Fin (2*d)) (Fin (2*d)) (Fin (n+1) → ℚ)) (quality : ℚ) :
    Alg (WrittenImprovementSig (n+1)) (Option (WrittenPlaneReply m)) :=
  (smoothSchedulerRun h U lattice enc D₀ V one quality).bind fun r =>
    Alg.step [] (smoothTowerResolve p T V E x ids lattice R
      (periodTowerTerminalForm (two_pos.trans_le h.two_le) (r.2.2.get (ω (2*d) 1))) r.2.1)

set_option maxHeartbeats 4500000 in
/-- All ending executions of the actual child scheduler give a correct
rank-two reply, under the indicated scheduler law contracts. -/
theorem smoothTowerChildReply_abides
    (h : ParOk (primePowerCalibration cap p (n+1), 2*d, 1))
    (hz : IsPrimitiveRoot ζ p) (hp : 2 < p) (incl : F ≤ L)
    (BA : Basis (Fin (n+1)) ℤ (𝓞 F)) (bA : ∀ i, (BA i : F) = α i)
    (BB : Basis (Fin m) ℤ (𝓞 L)) (bB : ∀ i, (BB i : L) = β i)
    (short : ∀ (v : Place F) j, |v (α j)| ≤ (p : ℝ)) (degree : n+1 ≤ p)
    (bounded : ∀ j (w : Place L), |w (β j)| ≤ (p : ℝ))
    (D₀ : Matrix (Fin (hz.powerBasis ℚ).dim) (Fin (n+1)) ℚ)
    (cols : ∀ i, D₀.col i = (hz.powerBasis ℚ).basis.equivFun ((BA i : F) : K))
    (one : Fin (n+1) → ℚ) (hOne : α.equivFun.symm one = 1)
    (hT : IsMultiplicationTable β T) (hV : IsMultiplicationTable α V)
    (hE : ∀ i j, E i j = β.repr (IntermediateField.inclusion incl (α j)) i) (v₀ : Place F)
    (Θ : ℕ) (pol : IsPow2 (Θ : ℚ)) (t : Fin m → ℚ)
    (ids : Fin d → Fin m) (lattice : WrittenLattice (n+1) (2*d))
    (dn : d ≤ cap)
    (R : Matrix (Fin (2*d)) (Fin (2*d)) (Fin (n+1) → ℚ))
    (inj : Function.Injective (R.map α.equivFun.symm).mulVec)
    (U : LatData F (Fin (2*d))) (enc : IsEncodingOf α lattice U.lat)
    {quality : ℚ} (lo : 1 ≤ quality) (hi : quality ≤ primePowerCallTheta cap p (n+1) (2*d) 1)
    (laws : Laws (writtenPlaneSig (n+1))) (failure : ℝ)
    (plane : ∀ s, ∀ μ ∈ laws (writtenImprovementPlaneQuery (primePowerCallTheta cap p (n+1) (2*d) 1) s),
      μ.prob {reply | ¬WrittenPlaneReply.Correct α (primePowerCallTheta cap p (n+1) (2*d) 1)
        (primePowerCallTheta_pow h) quality s reply} ≤ failure)
    (accurate : failure ≤ 1/32) (answers : AllowedAnswers (WrittenImprovementSig (n+1))) :
    letI : Algebra F L := (IntermediateField.inclusion incl).toRingHom.toAlgebra
    let q := writtenImprovementPlaneRead β Θ pol t
    ∀ (b : Basis (Fin d) F L), (∀ j, b j = β (ids j)) →
    let N := periodRelativeRestriction (periodRelativePlaneBasis b) q.lat q.gram (plane_over q.r_pos q.t)
    U.lat = N.pull (R.map α.equivFun.symm) inj →
    (smoothTowerChildReply h U lattice enc D₀ one T V E q.x ids R quality).Abides answers
      (WrittenImprovementCalls ((n+1)*p) (primePowerCallTheta cap p (n+1) (2*d) 1)
        (periodSchedulerSamplingRank (n+1) (2*d) (setting h).D))
      (fun out => ∃ reply, out = some reply ∧
        WrittenPlaneReply.Correct β Θ pol (primePowerTowerQuality p cap : ℚ) t reply) := by
  intro q b sel N eq
  let : Algebra F L := (IntermediateField.inclusion incl).toRingHom.toAlgebra
  let compare := smoothSchedulerRun_abides h hz BA bA short degree D₀ cols hV one hOne U lattice enc v₀
    lo hi laws failure plane accurate answers
  have row (w : Place F) : ∑ j, |w (α j)| ≤ (((n+1)*p : ℕ) : ℝ) :=
    (Finset.sum_le_sum (fun j _ => short w j)).trans_eq (by simp [Nat.cast_mul])
  unfold smoothTowerChildReply
  refine ⟨?_,compare.asks.bind fun _ _ => Alg.Asks.step⟩
  intro out reached
  obtain ⟨r,run,step⟩ := Alg.out_bind.1 reached
  obtain ⟨inv,roots⟩ := compare.sure r run
  have cert := smoothSchedulerCertificate h row BA bA hV one hOne U lattice enc v₀
    r.1 r.2.2 r.2.1 inv roots
  let W := r.2.1
  let M := r.2.2.get (ω (2*d) 1)
  let H := periodTowerTerminalForm (two_pos.trans_le h.two_le) M
  have hScale := smoothEnding_scaleForm h row BA bA hV one hOne U lattice enc v₀ r.1 r.2.2 W inv roots
  have Hspec := periodTowerTerminalForm_spec α (two_pos.trans_le h.two_le) M
  obtain ⟨apos,hint,hlo,hhi,hlog⟩ := hScale
  have poly g (hg : g ≤ U.lat.degree.rk ⊤) :
      U.lat.degree.polygon g ≤ U.lat.degree.polygonOf (chainOf WrittenSaturated.read W) g + 3/16 := by
    rw [U.lat.degree_rk_top, U.lat.rk_eq_card, Fintype.card_fin] at hg
    have e := (cert.sound hg).2
    norm_num only [Rat.cast_one, mul_one] at e
    exact e
  obtain ⟨reply,replied,correct⟩ := smoothTowerResolve_spec hz hp incl BA bA BB bB bounded hT hV hE Θ pol t ids lattice dn R H
    inj U enc W b sel eq inv.increasing cert.bot cert.top inv.term poly M.2.2 apos
    (Hspec.symm ▸ hint) (Hspec.symm ▸ hlo) (Hspec.symm ▸ hhi) hlog
  exact ⟨reply,(Alg.out_step.1 step).trans replied,correct⟩

end PrimeFiltration
