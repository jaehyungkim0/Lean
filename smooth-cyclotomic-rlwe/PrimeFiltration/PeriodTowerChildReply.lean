import PrimeFiltration.PeriodTowerResolve
import PrimeFiltration.PeriodTowerTerminalForm
import PrimeFiltration.PeriodDyadicCertificate

namespace PrimeFiltration.OneField

open QL QL.P01 QL.Approx QL.Boot QL.Shape QL.RankTwo Matrix Module NumberField RankOne

variable {p n m d : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K}
    {F L : IntermediateField ℚ K} [IsTotallyReal F] [IsTotallyReal L]
    {α : Basis (Fin (n+1)) ℚ F} {β : Basis (Fin m) ℚ L}
    {A : Fin (n+1) → Finset (ZMod p)} {B : Fin m → Finset (ZMod p)}
    [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]

/-- Run the child scheduler at tolerance one and read either its written
line reply or its written integral form reply. -/
noncomputable def periodTowerChildReply
    (h : ParOk (periodCalibration p (n+1), 2*d, 1))
    (U : LatData F (Fin (2*d))) (lattice : WrittenLattice (n+1) (2*d))
    (enc : IsEncodingOf α lattice U.lat) (A : Fin (n+1) → Finset (ZMod p))
    (up : Fin m → Finset ℕ) (x : ℚ) (ids : Fin d → Fin m)
    (R : Matrix (Fin (2*d)) (Fin (2*d)) (Fin (n+1) → ℚ)) (quality : ℚ) :
    Alg (WrittenImprovementSig (n+1)) (Option (WrittenPlaneReply m)) :=
  (periodDyadicSchedulerCycles h U lattice enc A quality).bind fun r =>
    Alg.step [] (periodTowerResolve p (fun i => (A i).image ZMod.val) up x ids lattice R
      (periodTowerTerminalForm (two_pos.trans_le h.two_le) (r.2.2.get (ω (2*d) 1))) r.2.1)

set_option maxHeartbeats 4500000 in
/-- All ending executions of the actual child scheduler give a correct
rank-two reply, under the indicated scheduler law contracts. -/
theorem periodTowerChildReply_abides
    (h : ParOk (periodCalibration p (n+1), 2*d, 1))
    (hz : IsPrimitiveRoot ζ p) (hp : 2 < p) (incl : F ≤ L)
    (hA : IsPeriodPresentation ζ F α A) (hB : IsPeriodPresentation ζ L β B)
    (sA : ∀ i, (A i).card = finrank F K) (sB : ∀ i, (B i).card = finrank L K)
    (realField : ∀ w : F →+* ℂ, ∃ v : F →+* ℝ, w = Complex.ofRealHom.comp v) (v₀ : Place F)
    (Θ : ℕ) (pol : IsPow2 (Θ : ℚ)) (t : Fin m → ℚ)
    (ids : Fin d → Fin m) (lattice : WrittenLattice (n+1) (2*d))
    (dn : d ≤ periodTowerPrimeBound p)
    (R : Matrix (Fin (2*d)) (Fin (2*d)) (Fin (n+1) → ℚ))
    (inj : Function.Injective (R.map α.equivFun.symm).mulVec)
    (U : LatData F (Fin (2*d))) (enc : IsEncodingOf α lattice U.lat)
    {quality : ℚ} (lo : 1 ≤ quality) (hi : quality ≤ periodSchedulerCallTheta p (n+1) (2*d) 1)
    (laws : Laws (writtenPlaneSig (n+1))) (failure : ℝ)
    (plane : ∀ s, ∀ μ ∈ laws (writtenImprovementPlaneQuery (periodSchedulerCallTheta p (n+1) (2*d) 1) s),
      μ.prob {a | ¬WrittenPlaneReply.Correct α (periodSchedulerCallTheta p (n+1) (2*d) 1)
        (periodSchedulerCallTheta_pow h) quality s a} ≤ failure)
    (accurate : failure ≤ 1/32) (answers : AllowedAnswers (WrittenImprovementSig (n+1))) :
    letI : Algebra F L := (IntermediateField.inclusion incl).toRingHom.toAlgebra
    let q := writtenImprovementPlaneRead β Θ pol t
    ∀ (b : Basis (Fin d) F L), (∀ j, b j = β (ids j)) →
    let N := periodRelativeRestriction (periodRelativePlaneBasis b) q.lat q.gram (plane_over q.r_pos q.t)
    U.lat = N.pull (R.map α.equivFun.symm) inj →
    (periodTowerChildReply h U lattice enc A (fun i => (B i).image ZMod.val) q.x ids R quality).Abides answers
      (WrittenImprovementCalls p (periodSchedulerCallTheta p (n+1) (2*d) 1)
        (periodSchedulerSamplingRank (n+1) (2*d) (periodSchedulerSetting h).D))
      (fun out => ∃ reply, out = some reply ∧
        WrittenPlaneReply.Correct β Θ pol (periodTowerQuality p (periodTowerPrimeBound p) : ℚ) t reply) := by
  intro q b sel N eq
  let : Algebra F L := (IntermediateField.inclusion incl).toRingHom.toAlgebra
  let compare := periodDyadicSchedulerCycles_compared h hz hA sA realField U lattice enc v₀
    lo hi laws failure plane accurate answers
  let certify := periodDyadicSchedulerCycles_certified h hz hA sA realField U lattice enc v₀
    lo hi laws failure plane accurate answers
  unfold periodTowerChildReply
  refine ⟨?_,compare.asks.bind fun _ _ => Alg.Asks.step⟩
  intro out reached
  obtain ⟨r,run,step⟩ := Alg.out_bind.1 reached
  obtain ⟨inv,roots⟩ := compare.sure r run
  have cert := certify.sure r run
  let W := r.2.1
  let M := r.2.2.get (ω (2*d) 1)
  let H := periodTowerTerminalForm (two_pos.trans_le h.two_le) M
  have hScale := periodDyadicEnding_scaleForm h hz hA sA realField U lattice enc v₀ r.1 r.2.2 W inv roots
  have Hspec := periodTowerTerminalForm_spec α (two_pos.trans_le h.two_le) M
  obtain ⟨apos,hint,hlo,hhi,hlog⟩ := hScale
  have poly g (hg : g ≤ U.lat.degree.rk ⊤) :
      U.lat.degree.polygon g ≤ U.lat.degree.polygonOf (chainOf WrittenSaturated.read W) g + 3/16 := by
    rw [U.lat.degree_rk_top, U.lat.rk_eq_card, Fintype.card_fin] at hg
    have e := (cert.sound hg).2
    norm_num only [Rat.cast_one, mul_one] at e
    exact e
  obtain ⟨reply,replied,correct⟩ := periodTowerResolve_spec hz hp incl hA hB sA sB Θ pol t ids lattice dn R H
    inj U enc W b sel eq inv.increasing cert.bot cert.top inv.term poly M.2.2 apos
    (Hspec.symm ▸ hint) (Hspec.symm ▸ hlo) (Hspec.symm ▸ hhi) hlog
  exact ⟨reply,(Alg.out_step.1 step).trans replied,correct⟩

end PrimeFiltration.OneField
